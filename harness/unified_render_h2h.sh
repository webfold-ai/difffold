#!/usr/bin/env bash
set -euo pipefail
# Reproduce paired output-renderer measurements without Cargo or a new dependency.
root=$(git rev-parse --show-toplevel)
base=${1:-6dae100f6f4f9941a13fb4f139e564b781f8689d}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$root" show "$base:src/unified.rs" > "$tmp/old.rs"
cp "$root/src/lines.rs" "$tmp/lines.rs"
cp "$root/src/unified.rs" "$tmp/new.rs"
cat > "$tmp/test.rs" <<'RUST'
mod lines;
mod old;
mod new;
use lines::Algo;
use std::{hint::black_box,time::Instant};
fn bytes(xs:&[u8], ending:bool)->Vec<u8>{
 let mut s=Vec::new(); for (i,x) in xs.iter().enumerate(){s.push(b'a'+*x);if i+1<xs.len()||ending{s.push(b'\n')}} s
}
fn seed(s:&mut u64)->u64{*s=s.wrapping_mul(6364136223846793005).wrapping_add(1);*s}
fn check() {
 let mut state=1;
 let mut n=0;
 for _ in 0..8000 {
  let a= (0..seed(&mut state)%30).map(|_|((seed(&mut state)>>32)%5) as u8).collect::<Vec<_>>();
  let b= (0..seed(&mut state)%30).map(|_|((seed(&mut state)>>32)%5) as u8).collect::<Vec<_>>();
  let a=bytes(&a,seed(&mut state)>>63!=0);let b=bytes(&b,seed(&mut state)>>63!=0);
  for algo in [Algo::Minimal,Algo::Histogram] {for ctx in [0,1,3,5,40]{
   let x=old::unified(&a,&b,"dir/æ.txt",ctx,algo);
   let y=new::unified(&a,&b,"dir/æ.txt",ctx,algo);
   assert_eq!(x,y,"ctx={ctx} a={a:?}, b={b:?}");n+=1;
  }}
 }
 for (a,b,ok,nk) in [
  (b"".as_slice(),b"".as_slice(),old::Kind::Create,new::Kind::Create),
  (b"".as_slice(),b"".as_slice(),old::Kind::Delete,new::Kind::Delete),
  (b"".as_slice(),b"x\ny".as_slice(),old::Kind::Create,new::Kind::Create),
  (b"x\ny".as_slice(),b"".as_slice(),old::Kind::Delete,new::Kind::Delete)]{
   for algo in [Algo::Minimal,Algo::Histogram]{for ctx in [0,3,5]{
    assert_eq!(old::unified_with(a,b,"file",ctx,algo,ok,"100644"),new::unified_with(a,b,"file",ctx,algo,nk,"100644"));n+=1;
   }}
 }
 println!("byte-equivalent cases={n}");
}
fn data(n:usize,every:usize)->(Vec<u8>,Vec<u8>){
 let mut a=String::new();let mut b=String::new();for i in 0..n {
  let line=format!("line {i:08} with a representative source value\n");
  a.push_str(&line);b.push_str(&line);if every!=0 && i%every==0{b.push_str("inserted unique marker\n")}
 }(a.into_bytes(),b.into_bytes())
}
fn time(a:&[u8],b:&[u8],ctx:usize,reps:usize,newf:bool)->f64{
 let mut out=Vec::new();for _ in 0..reps {let t=Instant::now();let p=if newf {new::unified(black_box(a),black_box(b),"file",ctx,Algo::Minimal)}else{old::unified(black_box(a),black_box(b),"file",ctx,Algo::Minimal)};black_box(p);out.push(t.elapsed().as_secs_f64()*1000.)}out.sort_by(f64::total_cmp);out[reps/2]
}
fn main(){
 if std::env::args().any(|x|x=="--check"){check();return}
 for (name,n,k,ctx) in [("unchanged",100000,0,3),("sparse-ctx3",100000,10000,3),("spread-ctx3",100000,50,3),("spread-ctx0",100000,50,0),("dense-ctx3",100000,3,3)]{
   let (a,b)=data(n,k);let oldp=old::unified(&a,&b,"file",ctx,Algo::Minimal);let newp=new::unified(&a,&b,"file",ctx,Algo::Minimal);assert_eq!(oldp,newp);
   let mut o=vec![];let mut nn=vec![];for i in 0..5 {if i%2==0{o.push(time(&a,&b,ctx,3,false));nn.push(time(&a,&b,ctx,3,true));}else{nn.push(time(&a,&b,ctx,3,true));o.push(time(&a,&b,ctx,3,false));}}
   o.sort_by(f64::total_cmp);nn.sort_by(f64::total_cmp);println!("{name} old_ms={:.4} new_ms={:.4} ratio={:.3} bytes={}",o[2],nn[2],o[2]/nn[2],newp.len());
 }
}

RUST
cd "$tmp"
rustc --edition 2021 -Awarnings -O test.rs -o test
./test --check
./test
