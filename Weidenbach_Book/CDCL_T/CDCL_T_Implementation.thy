theory CDCL_T_Implementation
  imports CDCL_T CDCL.CDCL_W_Implementation
begin

type_synonym 'v cdcl\<^sub>\<T>_state = \<open>'v cdcl\<^sub>W_restart_state_inv_st\<close>

text \<open>First the operations that remain unchanged\<close>

term \<open>do_conflict_step\<close>
thm do_conflict_step

term \<open>do_propagate_step\<close>
thm do_propagate_step

term \<open>do_skip_step\<close>
thm do_skip_step

term \<open>do_resolve_step\<close>
thm do_resolve_step

term \<open>do_decide_step\<close>
thm do_decide_step

text \<open>Now the new or changed operations\<close>
(*
  - We need a new backtrack version, since we are using obacktrack and NOT backtrack
  - We need a theory conflict rule which will essentially just ask our \<T>_solver
*)


text \<open>Difference between backtrack and obacktrack\<close>
term \<open>backtrack\<close>
thm do_backtrack_step
(*
inductive backtrack :: "'st \<Rightarrow> 'st \<Rightarrow> bool" for S :: 'st where
backtrack_rule: "
  conflicting S = Some (add_mset L D) \<Longrightarrow>
  (Decided K # M1, M2) \<in> set (get_all_ann_decomposition (trail S)) \<Longrightarrow>
  get_level (trail S) L = backtrack_lvl S \<Longrightarrow>
  get_level (trail S) L = get_maximum_level (trail S) (add_mset L D') \<Longrightarrow>
  get_maximum_level (trail S) D' \<equiv> i \<Longrightarrow>
  get_level (trail S) K = i + 1 \<Longrightarrow>
  D' \<subseteq># D \<Longrightarrow>
  clauses S \<Turnstile>pm add_mset L D' \<Longrightarrow>
  T \<sim> cons_trail (Propagated L (add_mset L D'))
        (reduce_trail_to M1
          (add_learned_cls (add_mset L D')
            (update_conflicting None S))) \<Longrightarrow>
  backtrack S T"

inductive obacktrack :: \<open>'st \<Rightarrow> 'st \<Rightarrow> bool\<close> for S :: 'st where
obacktrack_rule: \<open>
  conflicting S = Some (add_mset L D) \<Longrightarrow>
  (Decided K # M1, M2) \<in> set (get_all_ann_decomposition (trail S)) \<Longrightarrow>
  get_level (trail S) L = backtrack_lvl S \<Longrightarrow>
  get_level (trail S) L = get_maximum_level (trail S) (add_mset L D') \<Longrightarrow>
  get_maximum_level (trail S) D' \<equiv> i \<Longrightarrow>
  get_level (trail S) K = i + 1 \<Longrightarrow>
  D' \<subseteq># D \<Longrightarrow>
  clauses S + conflicting_clss S \<Turnstile>pm add_mset L D' \<Longrightarrow>
  T \<sim> cons_trail (Propagated L (add_mset L D'))
        (reduce_trail_to M1
          (add_learned_cls (add_mset L D')
            (update_conflicting None S))) \<Longrightarrow>
  obacktrack S T\<close>
*)


(*
definition do_conflict_step :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st\<close> where
"do_conflict_step S =
  (case S of
    (M, N, U, None) \<Rightarrow>
      (case find_conflict M (N @ U) of
        Some a \<Rightarrow> (M, N, U, Some a)
      | None \<Rightarrow> (M, N, U, None))
  | S \<Rightarrow> S)"

definition do_propagate_step :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st\<close> where
"do_propagate_step S =
  (case S of
    (M, N, U, None) \<Rightarrow>
      (case find_first_unit_clause (N @ U) M of
        Some (L, C) \<Rightarrow> (Propagated L C # M, N, U, None)
      | None \<Rightarrow> (M, N, U, None))
  | S \<Rightarrow> S)"

fun do_skip_step :: "'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st" where
"do_skip_step (Propagated L C # Ls, N, U, Some D) =
  (if -L \<notin> set D \<and> D \<noteq> []
  then (Ls, N, U, Some D)
  else (Propagated L C #Ls, N, U, Some D))" |
"do_skip_step S = S"

fun do_resolve_step :: "'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st" where
"do_resolve_step (Propagated L C # Ls, N, U, Some D) =
  (if -L \<in> set D \<and> maximum_level_code (remove1 (-L) D) (Propagated L C # Ls) = count_decided Ls
  then (Ls, N, U, Some (remdups (remove1 L C @ remove1 (-L) D)))
  else (Propagated L C # Ls, N, U, Some D))" |
"do_resolve_step S = S"

fun do_backtrack_step where
"do_backtrack_step (M, N, U, Some D) =
  (case find_level_decomp M D [] (count_decided M) of
    None \<Rightarrow> (M, N, U, Some D)
  | Some (L, j) \<Rightarrow>
    (case bt_cut j M of
      Some (Decided _ # Ls) \<Rightarrow> (Propagated L D # Ls, N, D # U, None)
    | _ \<Rightarrow> (M, N, U, Some D))
  )" |do_decide_step
"do_backtrack_step S = S"

fun do_decide_step where
"do_decide_step (M, N, U, None) =
  (case find_first_unused_var N (lits_of_l M) of
    None \<Rightarrow> (M, N, U, None)
  | Some L \<Rightarrow> (Decided L # M, N, U,  None))" |
"do_decide_step S = S"

fun do_if_not_equal where
"do_if_not_equal [] S = S" |
"do_if_not_equal (f # fs) S =
  (let T = f S in
   if T \<noteq> S then T else do_if_not_equal fs S)"

fun do_cdcl_step where
"do_cdcl_step S =
  do_if_not_equal [do_conflict_step, do_propagate_step, do_skip_step, do_resolve_step,
  do_backtrack_step, do_decide_step] S"

*)


(*
definition do_conflict_step :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st\<close> where
"do_conflict_step S =
  (case S of
    (M, N, U, None) \<Rightarrow>
      (case find_conflict M (N @ U) of
        Some a \<Rightarrow> (M, N, U, Some a)
      | None \<Rightarrow> (M, N, U, None))
  | S \<Rightarrow> S)"
*)
term \<open>reduce_trail_wrt_clause\<close>
term \<open>cut_trail_wrt_clause\<close>
(*
fun (in state\<^sub>W) cut_trail_wrt_clause where
"cut_trail_wrt_clause C [] S = S" |
"cut_trail_wrt_clause C (Decided L # M) S =
  (if -L \<in># C then S
    else cut_trail_wrt_clause C M (tl_trail S))" |
"cut_trail_wrt_clause C (Propagated L _ # M) S =
  (if -L \<in># C then S
    else cut_trail_wrt_clause C M (tl_trail S))"

definition (in state\<^sub>W) reduce_trail_wrt_clause :: "'v clause \<Rightarrow> 'st \<Rightarrow> 'st" where
"reduce_trail_wrt_clause C S = update_conflicting (Some C) (cut_trail_wrt_clause C (trail S) S)"
*)

fun cut_trail_wrt_clause_impl where
  \<open>cut_trail_wrt_clause_impl C [] = []\<close> |
  \<open>cut_trail_wrt_clause_impl C (Decided L # M) = (if -L \<in> C then M else cut_trail_wrt_clause_impl C M)\<close> |
  \<open>cut_trail_wrt_clause_impl C (Propagated L _ # M) = (if -L \<in> C then M else cut_trail_wrt_clause_impl C M)\<close>

definition do_conflict_opt_step :: \<open>('v literal list \<Rightarrow> 'v literal list option) \<Rightarrow> 'v cdcl\<^sub>\<T>_state \<Rightarrow> 'v cdcl\<^sub>\<T>_state\<close> where
  \<open>do_conflict_opt_step \<T>_solver S = 
    (case S of
      (M, N, U, None) \<Rightarrow> (case \<T>_solver (map lit_of M) of
                            Some \<mu> \<Rightarrow> (let D = remdups (map uminus \<mu>) 
                                      in (cut_trail_wrt_clause_impl (set D) M, N, U, Some D)) |
                            None \<Rightarrow> S)
    | S \<Rightarrow> S)\<close>

definition do_cdcl\<^sub>\<T>_step where
  \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S = 
    do_if_not_equal [do_conflict_step, do_propagate_step, do_skip_step, do_resolve_step,
    do_backtrack_step, do_decide_step, do_conflict_opt_step \<T>_solver]\<close>

(*I set the weight and additional information to unit (the weight must be forced to unit
  anyways, due to how I set up the locale)*)
definition state\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state \<Rightarrow>
    ('v, 'v clause) ann_lits \<times> 'v clauses \<times> 'v clauses \<times> 'v clause option \<times> unit \<times> unit\<close> where
  \<open>state\<^sub>\<T> S = (raw_trail S, raw_init_clss S, raw_learned_clss S, raw_conflicting S, (), ())\<close>

locale cdcl\<^sub>\<T>_impl =
  theory_context theory_entails_clauses theory_check P
  for
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_check :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and
    P :: \<open>'p\<close>
begin

sublocale conflict_driven_clause_learning\<^sub>\<T>
  \<open>(=)\<close>
  state\<^sub>\<T>
  raw_trail raw_init_clss raw_learned_clss raw_conflicting
  \<open>\<lambda>L (M, S). (L # M, S)\<close>
  \<open>\<lambda>(M, S). (tl M, S)\<close>
  \<open>\<lambda>C (M, N, U, S). (M, N, add_mset C U, S)\<close>
  \<open>\<lambda>C (M, N, U, S). (M, removeAll_mset C N, removeAll_mset C U, S)\<close>
  \<open>\<lambda>D (M, N, U, _). (M, N, U, D)\<close>
  \<open>\<lambda>N. ([], N, {#}, None)\<close>
  theory_entails_clauses theory_check P
  by unfold_locales (auto simp: state\<^sub>\<T>_def state\<^sub>W_ops.additional_info_def)

declare state_simp[simp del]

(*These help as it got a bit tedious to write toS and abs_state everyhwere. Additionally, this
  helps prevent mistakes that are well typed but mean the wrong thing, which I had plenty of
  by accident...*)
abbreviation all_struct_inv\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> bool\<close> where
  \<open>all_struct_inv\<^sub>\<T> S \<equiv> cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state (toS S))\<close>

abbreviation inv\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> bool\<close> where
  \<open>inv\<^sub>\<T> S \<equiv> cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state (toS S)) \<and> no_smaller_propa (toS S)\<close>

abbreviation stgy_step\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> bool\<close> where
  \<open>stgy_step\<^sub>\<T> S T \<equiv> cdcl_bnb_stgy (toS S) (toS T)\<close>

definition \<T>_solver_correct_some :: \<open>('v literal list \<Rightarrow> 'v literal list option) \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>\<T>_solver_correct_some \<T>_solver N \<longleftrightarrow> 
         (\<forall>Ms \<mu>. consistent_interp (set Ms) 
             \<longrightarrow> atm_of ` set Ms \<subseteq> atms_of_mm (mset (map mset N)) 
             \<longrightarrow> \<T>_solver Ms = Some \<mu>
             \<longrightarrow> (set \<mu> \<subseteq> set Ms) \<and> \<not>(set \<mu> \<Turnstile>\<^sub>\<T> P))\<close>

definition \<T>_solver_correct_none :: \<open>('v literal list \<Rightarrow> 'v literal list option) \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>\<T>_solver_correct_none \<T>_solver N \<longleftrightarrow> 
         (\<forall>Ms. consistent_interp (set Ms) 
             \<longrightarrow> atm_of ` set Ms \<subseteq> atms_of_mm (mset (map mset N)) 
             \<longrightarrow> \<T>_solver Ms = None
             \<longrightarrow> (set Ms) \<Turnstile>\<^sub>\<T> P)\<close>

lemma do_conflict_step\<^sub>_stgy\<^sub>\<T>: \<open>do_conflict_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_conflict_step S)\<close>
  by (simp add: cdcl_bnb_stgy.simps do_conflict_step)

lemma do_propagate_step_stgy\<^sub>\<T>: \<open>do_propagate_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_propagate_step S)\<close>
  by (simp add: cdcl_bnb_stgy.simps do_propagate_step)

lemma do_skip_step_stgy\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> do_skip_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_skip_step S)\<close>
  by (simp add: cdcl_bnb_bj.simps cdcl_bnb_stgy.simps do_skip_step ocdcl\<^sub>W_o.simps)
  
thm do_resolve_step
lemma do_resolve_step_stgy\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> all_struct_inv\<^sub>\<T> S \<Longrightarrow> do_resolve_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_resolve_step S)\<close>
proof (induction S rule: do_resolve_step.induct)
  case (1 L C M N U D)
  have
    "- L \<in> set D" and
    M: "maximum_level_code (remove1 (-L) D) (Propagated L C # M) = count_decided M"
    using 1(3) by (cases "mset D - {#- L#} = {#}",
        auto dest!: get_maximum_level_exists_lit_of_max_level[of _ "Propagated L C # M"]
        split: if_split_asm)+
  have "every_mark_is_a_conflict (toS (Propagated L C # M, N, U, Some D))"
    using 1(2) unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def
     cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_conflicting_def by simp
  then have "L \<in> set C" by fastforce
  then obtain C' where C: "mset C = add_mset L C'"
    by (metis in_multiset_in_set insert_DiffM)
  obtain D' where D: "mset D = add_mset (-L) D'"
    using \<open>- L \<in> set D\<close> by (metis in_multiset_in_set insert_DiffM)
  have D'L:  "D' + {#- L#} - {#-L#} = D'" by (auto simp add: multiset_eq_iff)
  have CL: "mset C - {#L#} + {#L#} = mset C" using \<open>L \<in> set C\<close> by (auto simp add: multiset_eq_iff)
  have "get_maximum_level (Propagated L (C' + {#L#}) # map convert M) D' = count_decided M"
    using M[simplified] unfolding maximum_level_code_eq_get_maximum_level C[symmetric] CL
    by (metis D D'L \<open>add_mset L C' = mset C\<close> add_single_right_eq_add_mset convert.simps(1)
        get_maximum_level_map_convert list.simps(9))
  then have
    "resolve
     (map convert (Propagated L C # M), mset `# mset N, mset `# mset U, Some (mset D))
     (map convert M, mset `# mset N, mset `# mset U,
       Some (((mset D - {#-L#}) \<union># (mset C - {#L#}))))"
  unfolding resolve.simps
  by (simp add: C D)
  moreover have
    "(map convert (Propagated L C # M), mset `# mset N, mset `# mset U, Some (mset D))
     = toS (Propagated L C # M, N, U, Some D)"
    by auto
  moreover
    have "distinct_mset (mset C)" and "distinct_mset (mset D)"
      using 1(2) unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def 
        cdcl\<^sub>W_restart_mset.distinct_cdcl\<^sub>W_state_def 
        by auto
    then have "(mset C - {#L#}) \<union># (mset D - {#- L#}) =
      remdups_mset (mset C - {#L#} + (mset D - {#- L#}))"
      by (auto simp: distinct_mset_rempdups_union_mset)
    then have "(map convert M, mset `# mset N, mset `# mset U,
    Some ((mset D - {#- L#}) \<union># (mset C - {#L#})))
    = toS (do_resolve_step (Propagated L C # M, N, U, Some D))"
    using \<open>- L \<in> set D\<close> M by (auto simp: ac_simps)
  ultimately show ?case
    using "1.prems"(1) cdcl_bnb_bj.resolve cdcl_bnb_other' ocdcl\<^sub>W_o.bj by metis
qed auto

(*TODO Backtrack*)
thm do_backtrack_step
lemma do_backtrack_step\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> all_struct_inv\<^sub>\<T> S \<Longrightarrow> do_backtrack_step S \<noteq> S \<Longrightarrow> obacktrack (toS S) (toS (do_backtrack_step S))\<close>
  sorry

lemma do_backtrack_step_stgy\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> all_struct_inv\<^sub>\<T> S \<Longrightarrow> do_backtrack_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_backtrack_step S)\<close>
  by (simp add: cdcl_bnb_bj.backtrack cdcl_bnb_stgy.simps do_backtrack_step\<^sub>\<T> ocdcl\<^sub>W_o.bj)

(*Backtrack end*)

lemma do_decide_step\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> do_decide_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_decide_step S)\<close>
  by (simp add: cdcl_bnb_stgy.simps do_decide_step ocdcl\<^sub>W_o.simps)

(*TODO conflict_opt*)
lemma conflict_opt_lemmas_here: \<open>True\<close> by auto
(*conflict_opt end*)
thm do_cdcl_step

end

end