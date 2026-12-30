# Shared extraction roots for the canonical and compact commands.
kernel_roots() {
    roots=(fill first_row row_cells cell_value del_cand ins_cand lower_bound diag_stage pick count_cell trim_row suffix_sums bound adiff umin Row::at)
    args=(); for r in "${roots[@]}"; do args+=(--start-from "crate::kernel::$r"); done
}
lines_roots() {
    args=(); for r in nl_mask word common_prefix common_suffix first_in_block last_in_block count_block count_byte count_true each; do args+=(--start-from "crate::lines::$r"); done
    for r in first_nl last_nl; do args+=(--start-from "crate::lines_core::$r"); done
}
ted_roots() { args=(--start-from crate::root_from_kids --start-from crate::ted::label_lower_bound --start-from crate::ted::fill_window --start-from crate::ted::within_td --start-from crate::ted::ted_oriented --start-from crate::ted::ted_stats --start-from crate::ted::check_core --start-from crate::ted::replay_core --start-from crate::ted::ted_mapping_with); }
myers_roots() {
    args=(); for r in common_prefix common_suffix snake snake_back line_start suffix_on_line_start count_block count_byte count_lines; do args+=(--start-from "crate::mcore::$r"); done
}
real_roots() {
    roots=${ROOTS:-"intern_seeded diff_histogram_ids diff_text_core diff_ids solve middle sweep forward forward_one forward_seq backward backward_one backward_seq snake snake_back common_prefix common_suffix split_lines count_lines line_start suffix_on_line_start first_nl last_nl"}
    args=(); for r in $roots; do args+=(--start-from "crate::lines::$r"); done
}
