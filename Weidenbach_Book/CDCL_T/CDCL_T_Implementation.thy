theory CDCL_T_Implementation
  imports CDCL_T CDCL.CDCL_W_Implementation
begin

type_synonym 'v cdcl\<^sub>\<T>_state = \<open>'v cdcl\<^sub>W_restart_state_inv_st\<close>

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
  \<open>cut_trail_wrt_clause_impl C (Decided L # M) = (if -L \<in> C then (Decided L # M) else cut_trail_wrt_clause_impl C M)\<close> |
  \<open>cut_trail_wrt_clause_impl C (Propagated L D # M) = (if -L \<in> C then (Propagated L D # M) else cut_trail_wrt_clause_impl C M)\<close>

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

lemma do_backtrack_step\<^sub>\<T>:
  assumes
    db: \<open>do_backtrack_step S \<noteq> S\<close> and
    inv: \<open>all_struct_inv\<^sub>\<T> S\<close>
  shows \<open>obacktrack (toS S) (toS (do_backtrack_step S))\<close>
proof (cases S, cases \<open>raw_conflicting S\<close>, goal_cases)
  case (1 M N U E)
  then show ?case using db by auto
next
  case (2 M N U E C) note S = this(1) and confl = this(2)
  have E: \<open>E = Some C\<close> using S confl by auto

  obtain L j where fd: \<open>find_level_decomp M C [] (count_decided M) = Some (L, j)\<close>
    using db unfolding S E by (cases C) (auto split: if_split_asm option.splits list.splits
        annotated_lit.splits)
  have
    "L \<in> set C" and
    j: "get_maximum_level M (mset (remove1 L C)) = j" and
    levL: "get_level M L = count_decided M"
    using find_level_decomp_some[OF fd] by auto
  obtain C' where C: "mset C = add_mset L (mset C')"
    using \<open>L \<in> set C\<close> by (metis ex_mset in_multiset_in_set insert_DiffM)
  obtain M2 where M2: "bt_cut j M = Some M2"
    using db fd unfolding S E by (auto split: option.splits)
  have "no_dup M"
    using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def S
    by (auto simp: comp_def)
  then obtain M1 K c where
    M1: "M2 = Decided K # M1" and lev_K: "get_level M K = j + 1" and
    c: "M = c @ M2"
    using bt_cut_some_decomp[OF _ M2] by (cases M2) auto
  have "j \<le> count_decided M" unfolding c j[symmetric]
    by (metis (mono_tags, lifting) count_decided_ge_get_maximum_level)
  have max_l_j: "maximum_level_code C' M = j"
    using db fd M2 C unfolding S E by (auto
        split: option.splits list.splits annotated_lit.splits
        dest!: find_level_decomp_some)[1]
  have "get_maximum_level M (mset C) \<ge> count_decided M"
    using \<open>L \<in> set C\<close> levL get_maximum_level_ge_get_level by (metis set_mset_mset)
  moreover have "get_maximum_level M (mset C) \<le> count_decided M"
    using count_decided_ge_get_maximum_level by blast
  ultimately have max_lev_count_dec: "get_maximum_level M (mset C) = count_decided M" by auto
  have clss_C: \<open>clauses (toS S) + conflicting_clss (toS S) \<Turnstile>pm mset C\<close> and
    M_C: \<open>M \<Turnstile>as CNot (mset C)\<close> and
    lev_inv: "cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv (abs_state (toS S))"
    using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clause_alt_def S E
      cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_conflicting_def by auto
  obtain M2' where M2': "(M2, M2') \<in> set (get_all_ann_decomposition M)"
    using bt_cut_in_get_all_ann_decomposition[OF \<open>no_dup M\<close> M2] by metis
  have decomp:
    "(Decided K # (map convert M1),
      (map convert M2')) \<in>
      set (get_all_ann_decomposition (map convert M))"
    using imageI[of _ _ "\<lambda>(a, b). (map convert a, map convert b)", OF M2'] j
    unfolding S E M1 by (simp add: get_all_ann_decomposition_map_convert)
  have decomp':
    "(Decided K # (map convert M1),
      (map convert M2')) \<in>
      set (get_all_ann_decomposition (raw_trail (toS S)))"
    using imageI[of _ _ "\<lambda>(a, b). (map convert a, map convert b)", OF M2'] j
    unfolding S E M1 by (simp add: get_all_ann_decomposition_map_convert)
  show ?case 
    apply (rule obacktrack_rule[of \<open>toS S\<close> L \<open>remove1_mset L (mset C)\<close> K \<open>(map convert M1)\<close> \<open>(map convert M2')\<close> \<open>remove1_mset L (mset C)\<close> j])
    subgoal using \<open>L \<in> set C\<close> unfolding S E M1 by auto
    subgoal using M2' decomp unfolding S by auto
    subgoal using levL unfolding S E M1 by auto
    subgoal using \<open>L \<in> set C\<close> levL \<open>get_maximum_level M (mset C) = count_decided M\<close>
      unfolding S E M1 by auto
    subgoal using j unfolding S E M1 by auto
    subgoal using \<open>L \<in> set C\<close> lev_K unfolding S E M1 by auto
    subgoal using S confl fd M2 M1 decomp \<open>L \<in> set C\<close> by (auto simp: reduce_trail_to' M2 c)
    subgoal using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def S
      using C S clss_C by (metis add_mset_diff_bothsides diff_empty) 
    subgoal using S confl fd M2 M1 decomp \<open>L \<in> set C\<close> by (auto simp: reduce_trail_to' M2 c)
    done
qed

lemma do_backtrack_step_stgy\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> all_struct_inv\<^sub>\<T> S \<Longrightarrow> do_backtrack_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_backtrack_step S)\<close>
  by (simp add: cdcl_bnb_bj.backtrack cdcl_bnb_stgy.simps do_backtrack_step\<^sub>\<T> ocdcl\<^sub>W_o.bj)

lemma do_decide_step\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> do_decide_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_decide_step S)\<close>
  by (simp add: cdcl_bnb_stgy.simps do_decide_step ocdcl\<^sub>W_o.simps)

(*TODO conflict_opt*)
lemma conflict_opt_lemmas_here: \<open>True\<close> by auto
(*conflict_opt end*)

end

end