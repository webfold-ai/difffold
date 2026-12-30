#!/usr/bin/env python3
"""Offline harness controls, not engine performance results."""
import csv
import json
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent

class PairedReceipt(unittest.TestCase):
    def test_complete_failed_and_immutable(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)
            (p/"manifest.tsv").write_text("dataset\tfixture\tbefore\tafter\nD\tF\ta\tb\n")
            df=p/"dfold"
            df.write_text("#!/usr/bin/env python3\nimport os,sys\nif os.getenv('INJECT_FAILURE') and 'difffold-refine' in sys.argv: sys.exit(3)\nprint('status=ok nodes_b=10 nodes_a=12 '+' '.join(f'{s}_{k}=1' for s in ('parse','convert','match','prod','refine') for k in ('med','min','max')))\n")
            omni=p/"omni"
            omni.write_text("#!/usr/bin/env python3\nimport csv,sys\nwith open(sys.argv[2],'w') as f:\n w=csv.DictWriter(f,fieldnames=[f'{s}_{k}_ms' for s in ('parse','load','diff') for k in ('med','min','max')]); w.writeheader(); w.writerow({k:1 for k in w.fieldnames})\n")
            df.chmod(0o755)
            omni.chmod(0o755)
            def command(out, failure=False):
                env=dict(os.environ)
                env.pop("INJECT_FAILURE",None)
                if failure: env["INJECT_FAILURE"]="1"
                return subprocess.run([sys.executable,str(ROOT/"paired_speed.py"),"--manifest",str(p/"manifest.tsv"),"--diffs",tmp,"--dfold-cli",str(df),"--omni-time",str(omni),"--out",str(out)],env=env,capture_output=True)
            for name,fail in [("success",False),("failure",True)]:
                out=p/(name+".csv")
                self.assertEqual(command(out,fail).returncode,int(fail))
                with out.open() as f: rows=list(csv.DictReader(f))
                attempts=[json.loads(x) for x in Path(str(out)+".attempts.jsonl").read_text().splitlines()]
                self.assertEqual(len(rows),int(not fail))
                self.assertEqual(len(attempts),5)
                self.assertEqual(attempts[-1]["incomplete"],int(fail))
                self.assertEqual(sum(a.get("status")=="failed" for a in attempts),int(fail))
                checksum=out.read_bytes()
                self.assertNotEqual(command(out).returncode,0)
                self.assertEqual(out.read_bytes(),checksum)

if __name__=="__main__": unittest.main()
