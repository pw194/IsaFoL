theory CDCL_T_Implementation
  imports CDCL_T CDCL.CDCL_W_Implementation
begin

section \<open>Simple Implementation of CDCL(\<T>)\<close>
text \<open>We reuse most functions from \<^file>\<open>../CDCL/CDCL_W_Implementation.thy\<close>\<close>

text 
\<open>
  Our concrete state is simply the 4-tuple of CDCL_W, (M, N, U, E) where
    \<triangleright> M is the trail
    \<triangleright> N are the initial clauses, also called irredundant clauses
    \<triangleright> U are the learned clauses, also called redundant clauses
    \<triangleright> E is the conflict position, which at any given point either holds \<^term>\<open>None\<close> if
      no conflict is present, or \<^term>\<open>Some C\<close> if we do have a conflicting clause to be analyzed
\<close>
type_synonym 'v cdcl\<^sub>\<T>_state = \<open>'v cdcl\<^sub>W_restart_state_inv_st\<close>

subsection \<open>Theory conflict implementation\<close>
text 
\<open>
  We reuse existing functions for decide, propagate, backjump and so on. The only operation that
  CDCL(\<T>) supports which isn't present yet is the implementation of the conflict_opt rule.
  This is implemented in two parts. 
    1. We ask our theory solver about the consistency of the current trail
    2. In case we obtain a theory lemma, we cut back the trail to the smallest sub-trail 
       that still falsifies the clause.
  Later we need to show that the implementation matches with the abstract conflict_opt trail 
  reduction, in order to also show that the concrete do_conflict_opt_step corresponds to an
  abstract step in the calculus.
\<close>
fun cut_trail_wrt_clause_impl where
  \<open>cut_trail_wrt_clause_impl C [] = []\<close> |
  \<open>cut_trail_wrt_clause_impl C (Decided L # M) = (if -L \<in> C then (Decided L # M) else cut_trail_wrt_clause_impl C M)\<close> |
  \<open>cut_trail_wrt_clause_impl C (Propagated L D # M) = (if -L \<in> C then (Propagated L D # M) else cut_trail_wrt_clause_impl C M)\<close>

text 
\<open>
  We now parametrize over a function that gives us the conflicting clause, based on the full trail M
  and the theory inconsistent part of the trail \<eta>. We do this because WIP
\<close>

type_synonym 'v conflict_clause_selector = \<open>('v literal, 'v literal, 'v literal list) annotated_lit list \<Rightarrow> 'v literal list \<Rightarrow> 'v literal list\<close> 

(* We take what the \<T>_solver gives us *)
definition theory_conflict :: \<open>'v conflict_clause_selector\<close> where
  \<open>theory_conflict _ \<eta> = remdups (map uminus \<eta>)\<close>

(* We take the negated decisions, which gives a clause entailed by N + \<T> *)
definition decision_conflict :: \<open>'v conflict_clause_selector\<close> where
  \<open>decision_conflict M _ = remdups (map (uminus o lit_of) (filter is_decided M))\<close>

definition do_conflict_opt_step :: \<open>'v solver\<^sub>\<T> \<Rightarrow> 'v conflict_clause_selector \<Rightarrow> 'v cdcl\<^sub>\<T>_state \<Rightarrow> 'v cdcl\<^sub>\<T>_state\<close> where
  \<open>do_conflict_opt_step \<T>_solver conflict_of S = 
    (case S of
      (M, N, U, None) \<Rightarrow> (case \<T>_solver (map lit_of M) of
                            Some \<eta> \<Rightarrow> (let D = conflict_of M \<eta> 
                                      in (cut_trail_wrt_clause_impl (set D) M, N, U, Some D)) |
                            None \<Rightarrow> S)
    | S \<Rightarrow> S)\<close>

subsection \<open>The step function\<close>

text \<open>TODO: Right now we only ask the theory after finding a total trail. I can play around with this\<close>
definition do_cdcl\<^sub>\<T>_step where
  \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S = 
    do_if_not_equal [do_conflict_step, do_propagate_step, do_skip_step, do_resolve_step,
    do_backtrack_step, do_decide_step, do_conflict_opt_step \<T>_solver decision_conflict] S\<close>

text \<open>We once again show that our initial clauses are not altered with any step\<close>
lemma snd_do_conflict_step: \<open>raw_init_clss (do_conflict_step S) = (raw_init_clss S)\<close>
  by (cases S; auto simp: do_conflict_step_def split: prod.splits option.splits)

lemma snd_do_propagate_step: \<open>raw_init_clss (do_propagate_step S) = (raw_init_clss S)\<close>
  by (cases S; auto simp: do_propagate_step_def split: prod.splits option.splits)

lemma snd_do_skip_step: \<open>raw_init_clss (do_skip_step S) = (raw_init_clss S)\<close>
  by (cases S rule: do_skip_step.cases) auto

lemma snd_do_resolve_step: \<open>raw_init_clss (do_resolve_step S) = (raw_init_clss S)\<close>
  by (cases S rule: do_resolve_step.cases) auto

lemma snd_do_backtrack_step: \<open>raw_init_clss (do_backtrack_step S) = (raw_init_clss S)\<close>
  by (cases S rule: do_backtrack_step.cases) (auto split: prod.splits option.splits list.splits annotated_lit.splits)

lemma snd_do_decide_step: \<open>raw_init_clss (do_decide_step S) = (raw_init_clss S)\<close>
  by (cases S rule: do_decide_step.cases) (auto split: option.splits)

lemma snd_do_conflict_opt_step: \<open>raw_init_clss (do_conflict_opt_step \<T>_solver conflict_of S) = (raw_init_clss S)\<close>
  by (cases S; auto simp: do_conflict_opt_step_def Let_def split: prod.splits option.splits)

lemma snd_do_cdcl\<^sub>\<T>_step: \<open>raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss S)\<close>
proof -
  have \<open>raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_conflict_step S)) \<or>
        raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_propagate_step S)) \<or>
        raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_skip_step S)) \<or>
        raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_resolve_step S)) \<or>
        raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_backtrack_step S)) \<or>
        raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_decide_step S)) \<or>
        raw_init_clss (do_cdcl\<^sub>\<T>_step \<T>_solver S) = (raw_init_clss (do_conflict_opt_step \<T>_solver decision_conflict S))\<close>
    by (auto simp: do_cdcl\<^sub>\<T>_step_def Let_def)
  then show ?thesis
    by (elim disjE; auto simp: snd_do_conflict_step snd_do_propagate_step snd_do_skip_step
          snd_do_resolve_step snd_do_backtrack_step snd_do_decide_step snd_do_conflict_opt_step)
qed

subsection \<open>The main loop\<close>
partial_function (tailrec) cdcl\<^sub>\<T>_partial where
  \<open>cdcl\<^sub>\<T>_partial \<T>_solver S =
  (let S' = do_cdcl\<^sub>\<T>_step \<T>_solver S in if S' = S then S else cdcl\<^sub>\<T>_partial \<T>_solver S')\<close>

text \<open>I declare this wrapper to de-duplicate clauses in it. This shifts the proof obligations, such
  that in the top-level file I can simply call this without having to adjust the preprocessing\<close>
definition run_cdcl\<^sub>\<T>_partial where
  \<open>run_cdcl\<^sub>\<T>_partial \<T>_solver N = cdcl\<^sub>\<T>_partial \<T>_solver ([], map remdups N, [], None)\<close>

declare cdcl\<^sub>\<T>_partial.simps[code]

subsection \<open>The main lemmas\<close>
text 
\<open>
  The path to the main theorem contains several steps:
    1. The step implementation corresponds to an abstract step. This is done by proving it for 
       every concrete step function 
    2. A fixpoint of any of the concrete step functions means that we can not apply the abstract
       rule as well
    3. Any reachable state that satisfies the invariant reaches a fixpoint
    4. The main soundness theorem
\<close>

subsubsection \<open>Sublocale proof\<close>
text
\<open>
  The definition \<open>state\<^sub>\<T>\<close> below us different than from the development of DPLL(\<T>). Here,
  \<open>state\<^sub>\<T>\<close> stands for the 

    state :: \<open>'st \<Rightarrow> ('v, 'v clause) ann_lits \<times> 'v clauses \<times> 
                'v clauses \<times> 'v clause option \<times> 'a \<times> 'b\<close>   

  function which, given some abstract state S, should map S to the canonical representation

    (M, N, U, E, W, ...) where 
      \<triangleright> M is our trail
      \<triangleright> N are the initial clauses
      \<triangleright> U are the learned clauses
      \<triangleright> E is the conflict position
      \<triangleright> W is a weight and
      \<triangleright> ... indicates additional information that we can encode

  Since I couldn't think of any additional information, I chose unit () for it. 
  The choice of weight is more interesting, as we could theoretically plug in our \<open>P\<close>
  here. Since \<open>P\<close> is computed from an input formula \<open>F\<close> however, and does not add anything to the
  later implementation in code, but merely for the proofs, I decided to not include it and also
  choose unit for the weight.
\<close>
definition state\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state \<Rightarrow>
    ('v, 'v clause) ann_lits \<times> 'v clauses \<times> 'v clauses \<times> 'v clause option \<times> unit \<times> unit\<close> where
  \<open>state\<^sub>\<T> S = (trail S, init_clss S, learned_clss S, conflicting S, (), ())\<close>

locale cdcl\<^sub>\<T>_impl =
  theory_context theory_entails_clauses theory_consistency P
  for
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_consistency :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and
    P :: \<open>'p\<close>
begin

sublocale conflict_driven_clause_learning\<^sub>\<T>
  \<open>(\<sim>m)\<close>
  state\<^sub>\<T>
  trail init_clss learned_clss conflicting
  cons_trail
  tl_trail
  add_learned_cls
  remove_cls
  update_conflicting
  init_state
  theory_entails_clauses theory_consistency P
  by unfold_locales
    (auto simp: state\<^sub>\<T>_def state_def cdcl\<^sub>W_restart_mset_state_eq_eq state\<^sub>W_ops.additional_info_def[of state\<^sub>\<T>]
       cdcl\<^sub>W_restart_mset.tl_trail_add_learned_cls_commute[unfolded cdcl\<^sub>W_restart_mset_state_eq_eq]
       cdcl\<^sub>W_restart_mset.tl_trail_update_conflicting[unfolded cdcl\<^sub>W_restart_mset_state_eq_eq]
       cdcl\<^sub>W_restart_mset.update_conflicting_update_conflicting[unfolded cdcl\<^sub>W_restart_mset_state_eq_eq]
       cdcl\<^sub>W_restart_mset.update_conflicting_itself[unfolded cdcl\<^sub>W_restart_mset_state_eq_eq] 
        simp del: cdcl\<^sub>W_restart_mset.state_simp)

declare state_simp[simp del]

(*Conflict clause test*)
definition conflict_clause_correct :: \<open>'v conflict_clause_selector \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>conflict_clause_correct conflict_of N
      \<longleftrightarrow> (\<forall>M \<eta>. consistent_interp (set (map lit_of M)) 
          \<longrightarrow> atm_of ` (set (map lit_of M)) \<subseteq> atms_of_mm (clss_of N)
          \<longrightarrow> all_decomposition_implies_m (clss_of N + simple_clss_theory (clss_of N)) (get_all_ann_decomposition M)
          \<longrightarrow> set \<eta> \<subseteq> set (map lit_of M) 
          \<longrightarrow> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P)
          \<longrightarrow> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}
          \<longrightarrow> ((mset (conflict_of M \<eta>)) \<in># (simple_clss_theory_mod_N (clss_of N)) 
              \<and> M \<Turnstile>as CNot (mset (conflict_of M \<eta>))))\<close>

lemma conflict_clause_correctI:
  assumes  \<open>\<And>M \<eta>. consistent_interp (set (map lit_of M))
           \<Longrightarrow> atm_of ` (set (map lit_of M)) \<subseteq> atms_of_mm (clss_of N)
           \<Longrightarrow> all_decomposition_implies_m (clss_of N + simple_clss_theory (clss_of N)) (get_all_ann_decomposition M)
           \<Longrightarrow> set \<eta> \<subseteq> set (map lit_of M)
           \<Longrightarrow> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P)
           \<Longrightarrow> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}
           \<Longrightarrow> ((mset (conflict_of M \<eta>)) \<in># (simple_clss_theory_mod_N (clss_of N)) 
                \<and> M \<Turnstile>as CNot (mset (conflict_of M \<eta>)))\<close>
  shows \<open>conflict_clause_correct conflict_of N\<close>
  unfolding conflict_clause_correct_def proof (intro allI impI)
  fix M :: \<open>('v literal, 'v literal, 'v literal list) annotated_lit list\<close> and \<eta>
  assume cons: \<open>consistent_interp (set (map lit_of M))\<close> and
         atms: \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close> and
       decomp: \<open>all_decomposition_implies_m (clss_of N + simple_clss_theory (clss_of N)) (get_all_ann_decomposition M)\<close> and
         sub: \<open>set \<eta> \<subseteq> set (map lit_of M)\<close> and
         inc: \<open>\<not> set \<eta> \<Turnstile>\<^sub>\<T> P\<close> and 
         tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#mset (remdups (map uminus \<eta>))#}\<close>
  then show \<open>mset (conflict_of M \<eta>) \<in># simple_clss_theory_mod_N (clss_of N) 
              \<and> M \<Turnstile>as CNot (mset (conflict_of M \<eta>))\<close>
    using assms by auto
qed

lemma conflict_clause_correctD:
  assumes \<open>conflict_clause_correct conflict_of N\<close> and
          \<open>consistent_interp (set (map lit_of M))\<close> and
          \<open>atm_of ` (set (map lit_of M)) \<subseteq> atms_of_mm (clss_of N)\<close> and
          \<open>all_decomposition_implies_m (clss_of N + simple_clss_theory (clss_of N)) (get_all_ann_decomposition M)\<close> and
          \<open>set \<eta> \<subseteq> set (map lit_of M)\<close> and
          \<open>\<not> (set \<eta> \<Turnstile>\<^sub>\<T> P)\<close> and
          \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
        shows \<open>(mset (conflict_of M \<eta>)) \<in># (simple_clss_theory_mod_N (clss_of N)) 
                \<and> M \<Turnstile>as CNot (mset (conflict_of M \<eta>))\<close>
  using assms conflict_clause_correct_def by auto

lemma theory_conflict_correct: \<open>conflict_clause_correct theory_conflict N\<close>
proof (intro conflict_clause_correctI)
  fix M :: \<open>('v literal, 'v literal, 'v literal list) annotated_lit list\<close> and \<eta>
  assume cons: \<open>consistent_interp (set (map lit_of M))\<close> and
         atms: \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close> and
         sub: \<open>set \<eta> \<subseteq> set (map lit_of M)\<close> and 
         inc: \<open>\<not> set \<eta> \<Turnstile>\<^sub>\<T> P\<close> and 
         tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#mset (remdups (map uminus \<eta>))#}\<close>

  have \<open>atms_of (mset (remdups (map uminus \<eta>))) \<subseteq> atms_of_mm (clss_of N)\<close>
    using atms sub by force
  moreover have \<open>\<not> tautology (mset (remdups (map uminus \<eta>)))\<close>
    using cons sub consistent_interp_subset consistent_interp_tautology by auto
  moreover have \<open>distinct_mset (mset (remdups (map uminus \<eta>)))\<close>
    by auto
  ultimately have \<open>mset (theory_conflict M \<eta>) \<in># simple_clss_theory (clss_of N)\<close>
    unfolding simple_clss_theory_def simple_clss_def theory_conflict_def
    using set_mset_simple_clss_theory simple_clss_theory_def tent 
    by (metis (no_types, lifting) ext mem_Collect_eq simple_clss_def)   
  then have A: \<open>mset (theory_conflict M \<eta>) \<in># simple_clss_theory_mod_N (clss_of N)\<close>
    unfolding theory_conflict_def simple_clss_theory_mod_N_def
    using simple_clss_theory_mod_N_def simple_clss_theory_subset_mod_N by (metis subset_iff)
  have B: \<open>M \<Turnstile>as CNot (mset (theory_conflict M \<eta>))\<close>
    unfolding theory_conflict_def using sub cons atms
    by (metis in_image_uminus_uminus list.set_map lits_of_l_unfold set_lit_of_is_lits_of_l set_remdups subset_code(1)) 
  show \<open>mset (theory_conflict M \<eta>) \<in># simple_clss_theory_mod_N (clss_of N) 
              \<and> M \<Turnstile>as CNot (mset (theory_conflict M \<eta>))\<close>
    using A B by auto
qed

lemma decision_conflict_correct: \<open>conflict_clause_correct decision_conflict N\<close>
proof (intro conflict_clause_correctI)
  fix M :: \<open>('v literal, 'v literal, 'v literal list) annotated_lit list\<close> and \<eta>
  assume cons: \<open>consistent_interp (set (map lit_of M))\<close> and
         atms: \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of N)\<close> and
         decomp: \<open>all_decomposition_implies_m (clss_of N + simple_clss_theory (clss_of N)) (get_all_ann_decomposition M)\<close> and
         sub: \<open>set \<eta> \<subseteq> set (map lit_of M)\<close> and 
         inc: \<open>\<not> set \<eta> \<Turnstile>\<^sub>\<T> P\<close> and 
         tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#mset (remdups (map uminus \<eta>))#}\<close>
  (*Show that we have a propositional conflict in our extended state*)
  have H1: \<open>consistent_interp (set \<eta>)\<close> 
    using cons sub consistent_interp_subset by auto
  have \<open>finite (set (map lit_of M))\<close>
    by auto 
  then have H2: \<open>finite (set \<eta>)\<close> 
    using sub by auto 
  obtain C where C1: \<open>(set \<eta> \<Turnstile>s CNot C)\<close> and
                 C2: \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#})\<close> and
                 C3: \<open>(C \<in> simple_clss (atm_of ` (set \<eta>)))\<close>
    using theory_conflict_assignment[OF H1 inc H2] by auto
  then have C_simple_N: \<open>C \<in> simple_clss (atms_of_ms (mset ` set N))\<close>
    using sub atms
    by (metis image_mono image_set set_mset_mset simple_clss_mono subsetD) 
  then have \<open>C \<in># simple_clss_theory (clss_of N)\<close>
    using C2 by (auto simp: set_mset_simple_clss_theory)
  then have C_mod_N: \<open>C \<in># simple_clss_theory (clss_of N)\<close>
    using C_simple_N by (auto simp: set_mset_simple_clss_theory_mod_N)
  have cnot: \<open>M \<Turnstile>as CNot C\<close> 
    using sub C1 by (metis set_lit_of_is_lits_of_l true_annots_true_cls true_clss_mono_left)

  (*Connecting the decision clause to the form of the used lemma*)
  have cls_eq: \<open>(mset (decision_conflict M \<eta>)) = (remdups_mset ((uminus \<circ> lit_of) `# filter_mset is_decided (mset M)))\<close>
    unfolding decision_conflict_def by auto 

  (*Then taking the decisions is always a valid choice as it is entailed*)
  have \<open>clss_of N + simple_clss_theory (clss_of N) \<Turnstile>pm (uminus \<circ> lit_of) `# filter_mset is_decided (mset M)\<close>
    using all_decomposition_implies_conflict_DECO_clause[OF decomp cnot] C_mod_N by auto
  then have \<open>clss_of N + simple_clss_theory (clss_of N) \<Turnstile>pm (remdups_mset ((uminus \<circ> lit_of) `# filter_mset is_decided (mset M)))\<close>
    by auto
  then have ent: \<open>clss_of N + simple_clss_theory (clss_of N) \<Turnstile>pm (mset (decision_conflict M \<eta>))\<close>
    using cls_eq by auto

  (*And also falsified*)
  have falsified: \<open>M \<Turnstile>as CNot (mset (decision_conflict M \<eta>))\<close>
    unfolding decision_conflict_def by (auto; metis dual_order.eq_iff entails_CNot_negate_ann_lits 
      image_mset_union multiset_partition negate_ann_lits_def true_annots_true_cls_def_iff_negation_in_model union_iff)  

  (*And it is a simple clause*)
  have \<open>atms_of (mset (decision_conflict M \<eta>)) \<subseteq> atms_of_mm (clss_of N)\<close>
    unfolding decision_conflict_def 
    using atms falsified
    by (metis (no_types, lifting) cdcl\<^sub>W_restart_mset.in_atms_neg_defined decision_conflict_def set_lit_of_is_lits_of_l subset_iff) 
  moreover have \<open>\<not> tautology (mset (decision_conflict M \<eta>))\<close>
    unfolding decision_conflict_def using cons falsified 
    by (metis consistent_CNot_not_tautology decision_conflict_def set_lit_of_is_lits_of_l true_annots_true_cls) 
  moreover have \<open>distinct_mset (mset (decision_conflict M \<eta>))\<close>
     unfolding decision_conflict_def by auto
  ultimately have dec_simple: \<open>(mset (decision_conflict M \<eta>)) \<in> simple_clss (atms_of_mm (clss_of N))\<close>
    unfolding simple_clss_def by auto
  show \<open>mset (decision_conflict M \<eta>) \<in># simple_clss_theory_mod_N (clss_of N) 
              \<and> M \<Turnstile>as CNot (mset (decision_conflict M \<eta>))\<close>
    unfolding simple_clss_theory_mod_N_def 
    using falsified ent dec_simple set_mset_simple_clss_theory_mod_N simple_clss_theory_mod_N_def 
    by (metis (lifting) ext mem_Collect_eq)
qed
(*Conflict clause test end*)

(*These help as it got a bit tedious to write toS and abs_state everywhere. Additionally, this
  helps prevent mistakes that are well typed but mean the wrong thing, which I had plenty of
  by accident...*)
abbreviation all_struct_inv\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> bool\<close> where
  \<open>all_struct_inv\<^sub>\<T> S \<equiv> cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state (toS S))\<close>

abbreviation inv\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> bool\<close> where
  \<open>inv\<^sub>\<T> S \<equiv> all_struct_inv\<^sub>\<T> S \<and> no_smaller_propa (toS S) \<and> cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state (toS S))\<close>

abbreviation stgy_step\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> 'v cdcl\<^sub>W_restart_state_inv_st \<Rightarrow> bool\<close> where
  \<open>stgy_step\<^sub>\<T> S T \<equiv> cdcl_bnb_stgy (toS S) (toS T)\<close>

(*Moreover, these translation lemmas can help as I often end up mixing up state and entailment
  definitions in various forms, which is extremely bad for automation...*)
lemma init_clss_raw_init_clss: \<open>init_clss (toS S) = clss_of (raw_init_clss S)\<close>
  by (cases S; auto simp: init_clss.simps)

lemma trail_raw_trail: \<open>trail (toS S) = map convert (raw_trail S)\<close>
  by (cases S; auto simp: trail.simps)

lemma learned_clss_raw_learned_clss: \<open>learned_clss (toS S) = clss_of (raw_learned_clss S)\<close>
  by (cases S; auto simp: learned_clss.simps)

lemma raw_conflicting: \<open>conflicting (toS S) = (map_option mset (raw_conflicting S))\<close>
  by (cases S; auto simp: conflicting.simps)

lemma clauses_clss_of: \<open>clauses (toS S) = (clss_of (raw_init_clss S) + clss_of (raw_learned_clss S))\<close>
  by (cases S; auto) 

(*------------------------------------------------------------------------------------------------*)

subsubsection \<open>Concrete steps are abstract steps\<close>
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
  then have "L \<in> set C" by (fastforce simp: cdcl\<^sub>W_restart_mset_state)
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
     (map convert (Propagated L C # M), clss_of N, mset `# mset U, Some (mset D))
     (map convert M, clss_of N, mset `# mset U,
       Some (((mset D - {#-L#}) \<union># (mset C - {#L#}))))"
  unfolding resolve.simps
  by (simp add: C D cdcl\<^sub>W_restart_mset_state)
  moreover have
    "(map convert (Propagated L C # M), clss_of N, mset `# mset U, Some (mset D))
     = toS (Propagated L C # M, N, U, Some D)"
    by auto
  moreover
    have "distinct_mset (mset C)" and "distinct_mset (mset D)"
      using 1(2) unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def 
        cdcl\<^sub>W_restart_mset.distinct_cdcl\<^sub>W_state_def 
        by (auto simp: cdcl\<^sub>W_restart_mset_state )
    then have "(mset C - {#L#}) \<union># (mset D - {#- L#}) =
      remdups_mset (mset C - {#L#} + (mset D - {#- L#}))"
      by (auto simp: distinct_mset_rempdups_union_mset)
    then have "(map convert M, clss_of N, mset `# mset U,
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
    by (auto simp: comp_def cdcl\<^sub>W_restart_mset_state )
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
      cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_conflicting_def by (auto simp: cdcl\<^sub>W_restart_mset_state )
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
      set (get_all_ann_decomposition (trail (toS S)))"
    using imageI[of _ _ "\<lambda>(a, b). (map convert a, map convert b)", OF M2'] j
    unfolding S E M1 by (simp add: cdcl\<^sub>W_restart_mset_state get_all_ann_decomposition_map_convert)
  show ?case 
    apply (rule obacktrack_rule[of \<open>toS S\<close> L \<open>remove1_mset L (mset C)\<close> K \<open>(map convert M1)\<close> \<open>(map convert M2')\<close> \<open>remove1_mset L (mset C)\<close> j])
    subgoal using \<open>L \<in> set C\<close> unfolding S E M1 by (auto simp: cdcl\<^sub>W_restart_mset_state)
    subgoal using M2' decomp unfolding S by (auto simp: cdcl\<^sub>W_restart_mset_state)
    subgoal using levL unfolding S E M1 by (auto simp: cdcl\<^sub>W_restart_mset_state)
    subgoal using \<open>L \<in> set C\<close> levL \<open>get_maximum_level M (mset C) = count_decided M\<close>
      unfolding S E M1 by (auto simp: cdcl\<^sub>W_restart_mset_state)
    subgoal using j unfolding S E M1 by (auto simp: cdcl\<^sub>W_restart_mset_state)
    subgoal using \<open>L \<in> set C\<close> lev_K unfolding S E M1 by (auto simp: cdcl\<^sub>W_restart_mset_state)
    subgoal using S confl fd M2 M1 decomp \<open>L \<in> set C\<close> by (auto simp: cdcl\<^sub>W_restart_mset_reduce_trail_to M2 c)
    subgoal using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def S
      using C S clss_C by (metis add_mset_diff_bothsides diff_empty) 
    subgoal using S confl fd M2 M1 decomp \<open>L \<in> set C\<close> by (auto simp: cdcl\<^sub>W_restart_mset_state cdcl\<^sub>W_restart_mset_reduce_trail_to M2 c)
    done
qed

lemma do_backtrack_step_stgy\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> all_struct_inv\<^sub>\<T> S \<Longrightarrow> do_backtrack_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_backtrack_step S)\<close>
  by (simp add: cdcl_bnb_bj.backtrack cdcl_bnb_stgy.simps do_backtrack_step\<^sub>\<T> ocdcl\<^sub>W_o.bj)

lemma do_decide_step_stgy\<^sub>\<T>: \<open>no_confl_prop_impr (toS S) \<Longrightarrow> do_decide_step S \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_decide_step S)\<close>
  by (simp add: cdcl_bnb_stgy.simps do_decide_step ocdcl\<^sub>W_o.simps)

text 
\<open>
  For the \<open>do_conflict_opt_step\<^sub>\<T>\<close> lemma we require several lemma about the trail cut as well
  as the all_decomposition_implies invariant
\<close>

lemma cut_toS_commute:
  \<open>toS (cut_trail_wrt_clause_impl (set C) M, N, U, E) =
   cut_trail_wrt_clause (mset C) (map convert M) (toS (M, N, U, E))\<close>
  by (induction M rule: ann_lit_list_induct) (auto simp: cdcl\<^sub>W_restart_mset_state)

lemma cut_update_commute:
  \<open>update_conflicting (Some (mset (remdups (map uminus \<eta>))))
     (cut_trail_wrt_clause (mset (remdups (map uminus \<eta>))) (map convert M) (toS (M, N, U, None))) =
   cut_trail_wrt_clause (mset (remdups (map uminus \<eta>))) (map convert M)
     (toS (M, N, U, Some (remdups (map uminus \<eta>))))\<close>
  by (induction M rule: ann_lit_list_induct) (auto simp: cdcl\<^sub>W_restart_mset_state)

lemma update_conflicting_update_conflicting_eq[simp]:
  \<open>update_conflicting D (update_conflicting D' S) = update_conflicting D S\<close>
  by (cases S) (auto simp: cdcl\<^sub>W_restart_mset_state)

lemma all_decomposition_convert:
  assumes \<open>all_decomposition_implies_m N (get_all_ann_decomposition (map convert M))\<close>
  shows \<open>all_decomposition_implies_m N (get_all_ann_decomposition M)\<close>
  using assms unfolding get_all_ann_decomposition_map_convert all_decomposition_implies_def
  by (auto simp: image_image)

lemma all_decomposition_entailed:
  assumes \<open>all_decomposition_implies_m (N + U) (get_all_ann_decomposition M)\<close> and
          \<open>set_mset N \<Turnstile>ps set_mset U\<close>
        shows \<open>all_decomposition_implies_m N (get_all_ann_decomposition M)\<close>
  unfolding all_decomposition_implies_def proof(intro ballI case_prodI2)
  fix x Ls seen
  assume \<open>x \<in> set (get_all_ann_decomposition M)\<close> and 
         \<open>x = (Ls, seen)\<close>
  then have H: \<open>unmark_l Ls \<union> set_mset (N + U) \<Turnstile>ps unmark_l seen\<close>
    using assms by (auto simp: all_decomposition_implies_def)
  have H': \<open>set_mset N \<Turnstile>ps set_mset (N + U)\<close>
    using assms(2) by (simp add: all_in_true_clss_clss) 
  show \<open>unmark_l Ls \<union> set_mset N \<Turnstile>ps unmark_l seen\<close>
    by (rule true_clss_clss_generalise_true_clss_clss[OF H H'])
qed

lemma true_clss_cls_all_true_clss_clss: 
  assumes \<open>\<forall>C \<in> N'. N \<Turnstile>p C\<close> 
  shows \<open>N \<Turnstile>ps N'\<close>
  unfolding true_clss_clss_def proof (intro allI, intro impI)
  fix I
  assume tot: \<open>total_over_m I (N \<union> N')\<close> and
        cons: \<open>consistent_interp I\<close> and
         sat: \<open>I \<Turnstile>s N\<close>
  show \<open>I \<Turnstile>s N'\<close>
    using assms cons sat tot 
    by (metis Set.set_insert insert_is_Un total_over_m_union true_clss_cls_def true_clss_def) 
qed
   
lemma simple_clss_entails_mod_N: \<open>set_mset (clss_of (raw_init_clss S) + simple_clss_theory (clss_of (raw_init_clss S))) 
   \<Turnstile>ps set_mset (clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S)))\<close>
proof (intro true_clss_cls_all_true_clss_clss, intro ballI)
  fix C
  assume \<open>C \<in># clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S))\<close>
  then show \<open>clss_of (raw_init_clss S) + simple_clss_theory (clss_of (raw_init_clss S)) \<Turnstile>pm C\<close>
    using set_mset_simple_clss_theory_mod_N by auto
qed

lemma do_conflict_opt_step\<^sub>\<T>:
  assumes invT: \<open>inv\<^sub>\<T> S\<close> and
          conf_opt: \<open>(do_conflict_opt_step \<T>_solver conflict_of S) \<noteq> S\<close> and
          solver: \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S)\<close> and
          conflict_cls: \<open>conflict_clause_correct conflict_of (raw_init_clss S)\<close>
  shows \<open>conflict_opt (toS S) (toS (do_conflict_opt_step \<T>_solver conflict_of S))\<close>
proof (cases S; cases \<open>raw_conflicting S\<close>, goal_cases)
  case (1 M N U E)
  have inv: \<open>all_struct_inv\<^sub>\<T> S\<close> using invT by auto
  have learned: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state (toS S))\<close>
    using invT by auto
  have init: \<open>(raw_trail S, raw_init_clss S, raw_learned_clss S, raw_conflicting S) = (M, N, U, None)\<close>
    using 1 by auto
  have init': \<open>(trail (toS S), init_clss (toS S), learned_clss (toS S), conflicting (toS S)) 
          = (map convert M, mset (map mset N), mset (map mset U), None)\<close> using 1 by (auto simp: cdcl\<^sub>W_restart_mset_state)
  have init_M': \<open>lits_of_l (trail (abs_state (toS S))) = (set (map lit_of M))\<close>
    using 1 unfolding abs_state_def by (simp add: cdcl\<^sub>W_restart_mset_state; metis list.set_map lits_of_map_convert lits_of_def)
  show ?case proof (cases \<open>\<T>_solver (map lit_of M)\<close>)
    case None
    then have \<open>(do_conflict_opt_step \<T>_solver conflict_of S) = S\<close> 
      using 1 by (auto simp: do_conflict_opt_step_def)
    then show ?thesis using conf_opt 
      by auto 
  next
    case (Some \<eta>)
    let ?D = \<open>mset (remdups (map uminus \<eta>))\<close>
    let ?Ds = \<open>(remdups (map uminus \<eta>))\<close>
    let ?mD = \<open>{# ?D #}\<close>
    let ?E = \<open>mset (conflict_of M \<eta>)\<close>
    let ?Es = \<open>(conflict_of M \<eta>)\<close>

    (*Obtain the \<T>_solver correctness conclusion*)
    have \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv (abs_state (toS S))\<close>
      using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def by auto
    then have cons: \<open>consistent_interp (set (map lit_of M))\<close>
      using inv init_M' unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def by auto 
    have \<open>cdcl\<^sub>W_restart_mset.no_strange_atm (abs_state (toS S))\<close>
      using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def by auto
    then have atms: \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (mset (map mset N))\<close>
      using init_M' unfolding cdcl\<^sub>W_restart_mset.no_strange_atm_def
      using \<open>cdcl\<^sub>W_restart_mset.no_strange_atm (abs_state (toS S))\<close> init' no_strange_atm_decomp(4) 
            no_strange_atm_no_strange_atm trail_trail by auto 
    have sub: \<open>set \<eta> \<subseteq> (lits_of_l M)\<close> and inc: \<open>\<not> set \<eta> \<Turnstile>\<^sub>\<T> P\<close> and tent:\<open>P \<Turnstile>\<^sub>\<T>\<^sub>s ?mD\<close>
      using Some \<T>_solver_correctD1[OF solver] atms cons init set_lit_of_is_lits_of_l
      by blast+ 
    then have sub': \<open>set \<eta> \<subseteq> set (map lit_of M)\<close>
      using set_lit_of_is_lits_of_l by auto

  (*Obtain the conflict clause correctness conclusion*)
    have H1: \<open>atm_of ` set (map lit_of M) \<subseteq> atms_of_mm (clss_of (raw_init_clss S))\<close> 
      using atms using init by blast
    have H2: \<open>clss_of (raw_init_clss S) = (clss_of N)\<close> 
      using init by auto 
    have \<open>all_decomposition_implies_m (clauses (trail (toS S), init_clss (toS S) + conflicting_clss (toS S), learned_clss (toS S), conflicting (toS S)))
      (get_all_ann_decomposition (trail (trail (toS S), init_clss (toS S) + conflicting_clss (toS S), learned_clss (toS S), conflicting (toS S))))\<close>
      using inv by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def abs_state_def)
    then have \<open>all_decomposition_implies_m (init_clss (toS S) + conflicting_clss (toS S) + learned_clss (toS S)) (get_all_ann_decomposition (trail (toS S)))\<close>
      by (auto simp: trail.simps)
    then have \<open>all_decomposition_implies_m (clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S)) + clss_of (raw_learned_clss S)) 
                      (get_all_ann_decomposition (map convert (raw_trail S)))\<close>
      by (simp only: conflicting_clss_def theory_entailed_clauses_def init_clss_raw_init_clss trail_raw_trail learned_clss_raw_learned_clss)
    then have \<open>all_decomposition_implies_m (clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S)) + clss_of (raw_learned_clss S)) 
                      (get_all_ann_decomposition (map convert M))\<close>
      using init by auto 
    then have \<open>all_decomposition_implies_m (clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S)) + clss_of (raw_learned_clss S)) 
                      (get_all_ann_decomposition M)\<close>
      using all_decomposition_convert by blast
    then have \<open>all_decomposition_implies_m (clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S)))
                      (get_all_ann_decomposition M)\<close>
      using all_decomposition_entailed[of \<open>clss_of (raw_init_clss S) + simple_clss_theory_mod_N (clss_of (raw_init_clss S))\<close> \<open>clss_of (raw_learned_clss S)\<close>] 
      using learned unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init_def
      using conflicting_clss_def init_clss_raw_init_clss learned_clss_learned_clss(1,2) learned_clss_raw_learned_clss theory_entailed_clauses_def 
      by metis 
    then have decomp: \<open>all_decomposition_implies_m (clss_of (raw_init_clss S) + simple_clss_theory (clss_of (raw_init_clss S))) (get_all_ann_decomposition M)\<close>
      using simple_clss_entails_mod_N all_decomposition_entailed 
      by (meson all_decomposition_implies_mono mset_subset_eq_add_right set_mset_mono)  
    have ent_mod_N: \<open>?E \<in># simple_clss_theory_mod_N (clss_of N)\<close> and falsified: \<open>M \<Turnstile>as CNot ?E\<close>
      using conflict_clause_correctD[OF conflict_cls cons H1 decomp sub' inc tent] H2 by auto
    then have in_conf: \<open>?E \<in># conflicting_clss (toS S)\<close> 
      unfolding conflicting_clss_def weight\<^sub>\<T>_def theory_entailed_clauses_def
      using H2 init_clss_raw_init_clss by metis

    (*Concrete and abstract trail cut matches*)
    have \<open>toS (do_conflict_opt_step \<T>_solver conflict_of S) = toS ((cut_trail_wrt_clause_impl (set ?Es) M, N, U, Some ?Es))\<close>
      unfolding do_conflict_opt_step_def using Some 1 by (auto simp: Let_def split: prod.splits)
    also have \<open>... = (cut_trail_wrt_clause ?E (map convert M) (toS (M, N, U, Some ?Es)))\<close>
      using cut_toS_commute[of ?Es M N U \<open>Some ?Es\<close>] by auto 
    also have \<open>... = (update_conflicting (Some ?E) (cut_trail_wrt_clause ?E (map convert M) (toS (M, N, U, None))))\<close>
      using cut_update_commute cut_toS_commute by (metis (no_types, lifting) option.simps(9) toS.simps update_conflicting.simps) 
    also have \<open>... = (update_conflicting (Some ?E) (cut_trail_wrt_clause ?E (trail (toS S)) (toS S)))\<close>
      using init' init by (simp add: 1(1)) 
    also have \<open>... = (update_conflicting (Some ?E) (reduce_trail_wrt_clause ?E (toS S)))\<close>
      unfolding reduce_trail_wrt_clause_def by (simp add: update_conflicting_update_conflicting) 
    finally show ?thesis using Some conflict_opt_rule[of ?E \<open>toS S\<close> \<open>(toS (do_conflict_opt_step \<T>_solver conflict_of S))\<close>]
        in_conf init init' using conflict_opt.simps using falsified by auto
  qed
next
  case (2 M N U E C)
  then show ?case using conf_opt by (auto simp: do_conflict_opt_step_def)
qed

lemma do_conflict_opt_step_stgy\<^sub>\<T>: \<open>inv\<^sub>\<T> S \<Longrightarrow> \<T>_solver_correct \<T>_solver (raw_init_clss S) \<Longrightarrow> conflict_clause_correct conflict_of (raw_init_clss S)
      \<Longrightarrow> (do_conflict_opt_step \<T>_solver conflict_of S) \<noteq> S \<Longrightarrow> stgy_step\<^sub>\<T> S (do_conflict_opt_step \<T>_solver conflict_of S)\<close>
  using cdcl_bnb_conflict_opt do_conflict_opt_step\<^sub>\<T> by auto

lemma do_cdcl\<^sub>\<T>_step_stgy:
  assumes inv: \<open>inv\<^sub>\<T> S\<close> and
       solver: \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S)\<close> and
         step: \<open>(do_cdcl\<^sub>\<T>_step \<T>_solver S) \<noteq> S\<close>
       shows \<open>stgy_step\<^sub>\<T> S (do_cdcl\<^sub>\<T>_step \<T>_solver S)\<close>
    using assms
    by (auto simp: do_cdcl\<^sub>\<T>_step_def Let_def
      do_conflict_step\<^sub>_stgy\<^sub>\<T> do_propagate_step_stgy\<^sub>\<T> do_skip_step_stgy\<^sub>\<T>
      do_resolve_step_stgy\<^sub>\<T> do_conflict_opt_step_stgy\<^sub>\<T> do_backtrack_step_stgy\<^sub>\<T>
      do_decide_step_stgy\<^sub>\<T> do_conflict_step_no_step do_propagate_step_no_step
      cdcl_bnb_stgy.intros ocdcl\<^sub>W_o.intros theory_conflict_correct decision_conflict_correct)

subsubsection \<open>Concrete fixpoints are abstract fixpoints\<close>

lemma do_skip_step_no_absI: \<open>no_step skip (toS S) \<Longrightarrow> no_step skip (abs_state (toS S))\<close>
  unfolding skip.simps 
  by (cases S) (auto simp: cdcl\<^sub>W_restart_mset_state cdcl\<^sub>W_restart_mset_state_eq_eq)

lemma do_resolve_step_no_absI: \<open>no_step resolve (toS S) \<Longrightarrow> no_step resolve (abs_state (toS S))\<close>
  unfolding resolve.simps 
  by (cases S) (auto simp: cdcl\<^sub>W_restart_mset_state cdcl\<^sub>W_restart_mset_state_eq_eq) 

lemma do_obacktrack_step_no: 
  assumes st: "do_backtrack_step S = S" and
    inv: "all_struct_inv\<^sub>\<T> S" and
    ns: \<open>no_step skip (toS S)\<close> \<open>no_step resolve (toS S)\<close>
  shows "no_step obacktrack (toS S)" 
proof (rule ccontr, cases S, cases "raw_conflicting S", goal_cases)
  case 1
  then show ?case using st by (auto simp: cdcl\<^sub>W_restart_mset_state split: option.splits elim: obacktrackE)
next
  case (2 M N U E C) note bt = this(1) and S = this(2) and confl = this(3)
  have E: "E = Some C" using S confl by auto
  have ns': \<open>no_step (cdcl\<^sub>W_restart_mset.skip) (abs_state (toS S))\<close> 
            \<open>no_step (cdcl\<^sub>W_restart_mset.resolve) (abs_state (toS S))\<close>
    by (simp add: do_skip_step_no_absI ns(1), simp add: do_resolve_step_no_absI ns(2))
  then obtain T' where \<open>cdcl\<^sub>W_restart_mset.simple_backtrack (abs_state (toS S)) T'\<close>
    using cdcl\<^sub>W_restart_mset.no_analyse_backtrack_Ex_simple_backtrack[of \<open>abs_state (toS S)\<close>]
      backtrack_backtrack[of \<open>toS S\<close>] bt inv ns unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def
    by meson
  then obtain K j M1 M2 L D where
    CE: "map_option mset (raw_conflicting S) = Some (add_mset L D)" and
    decomp: "(Decided K # M1, M2) \<in> set (get_all_ann_decomposition (raw_trail S))" and
    levL: "get_level (raw_trail S) L =  count_decided (trail (toS S))" and
    k: "get_level (raw_trail S) L = get_maximum_level (raw_trail S) (add_mset L D)" and
    j: "get_maximum_level (raw_trail S) D \<equiv> j" and
    lev_K: "get_level (raw_trail S) K = Suc j"
    apply clarsimp
    apply (elim cdcl\<^sub>W_restart_mset.simple_backtrackE)
    apply (cases S)
    by (auto simp add: cdcl\<^sub>W_restart_mset_state get_all_ann_decomposition_map_convert reduce_trail_to
      Decided_convert_iff)
  obtain c where c: "raw_trail S = c @ M2 @ Decided K # M1"
    using decomp by blast
  have n_d: "no_dup M"
    using inv S unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def
    by (auto simp: cdcl\<^sub>W_restart_mset_state comp_def)
  then have "count_decided (trail (toS S)) > j"
    using j count_decided_ge_get_maximum_level[of "raw_trail S" "D"]
    count_decided_ge_get_level[of "raw_trail S" K] decomp lev_K
    unfolding k S by (auto simp: cdcl\<^sub>W_restart_mset_state get_all_ann_decomposition_map_convert)
  have CD: "mset C =  add_mset L D"
    using CE confl by auto
  then have L_C: \<open>L \<in> set C\<close>
    using set_mset_mset by fastforce
  have "find_level_decomp M C [] (count_decided (trail (toS S))) \<noteq> None"
    apply rule
    apply (drule find_level_decomp_none[of _ _ _ _ L \<open>remove1 L C\<close>])
    using L_C CD \<open>count_decided (trail (toS S)) > j\<close> mset_eq_setD S levL unfolding k[symmetric] j[symmetric]
    by (auto simp: ac_simps)
  then obtain L' j' where fd_some: "find_level_decomp M C [] (count_decided (trail (toS S))) = Some (L', j')"
    by (cases "find_level_decomp M C [] (count_decided (trail (toS S)))") auto
  have L': "L' = L"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have "L' \<in># D"
      using fd_some find_level_decomp_some set_mset_mset
      by (metis CD insert_iff set_mset_add_mset_insert)
    then have "get_level M L' \<le> get_maximum_level M D"
      using get_maximum_level_ge_get_level by blast
    then show False
      using \<open>count_decided (trail (toS S)) > j\<close> j
        find_level_decomp_some[OF fd_some] S by auto
  qed
  then have j': "j' = j" using find_level_decomp_some[OF fd_some] j S CD by auto

  obtain c' M1' where cM: "M = c' @ Decided K # M1'"
    apply (rule map_mmset_of_mlit_eq_cons[of M "map convert (c @ M2)"
      "map convert (Decided K # M1)"])
      using c S apply simp
    apply (rule map_mmset_of_mlit_eq_cons[of _ "map convert [Decided K]" "map convert M1"])
     apply auto[]
    apply (rename_tac a b' aa b, case_tac aa)
     apply auto[]
    apply (rename_tac a b' aa b, case_tac aa)
    by auto
  have btc_none: "bt_cut j M \<noteq> None"
    apply (rule bt_cut_not_none[of M ])
      using n_d cM S lev_K S apply blast+
    using lev_K S by auto
  show ?case using st n_d fd_some L' j' btc_none unfolding S E
    by (auto simp: cdcl\<^sub>W_restart_mset_state dest: bt_cut_some_decomp)
qed

lemma no_decide_total:
  assumes no_dec: \<open>no_step decide (toS S)\<close> and
          no_conf: \<open>conflicting (toS S) = None\<close>
  shows \<open>atms_of_mm (init_clss (toS S)) \<subseteq> atm_of ` lits_of_l (trail (toS S))\<close>
proof
  fix a
  assume a: \<open>a \<in> atms_of_mm (init_clss (toS S))\<close>
  show \<open>a \<in> atm_of ` lits_of_l (trail (toS S))\<close>
  proof (rule ccontr)
    assume \<open>a \<notin> atm_of ` lits_of_l (trail (toS S))\<close>
    then have \<open>undefined_lit (trail (toS S)) (Pos a)\<close>
      by (auto simp: Decided_Propagated_in_iff_in_lits_of_l rev_image_eqI
                     atm_of_in_atm_of_set_iff_in_set_or_uminus_in_set)
    then have \<open>decide (toS S) (cons_trail (Decided (Pos a)) (toS S))\<close>
      using no_conf a decide.simps by auto
      
    then show False
      using no_dec by blast
  qed
qed

lemma do_conflict_opt_step_no: 
  assumes st: \<open>do_conflict_opt_step \<T>_solver conflict_of S = S\<close> and
      no_dec: \<open>no_step decide (toS S)\<close> and
      no_conf: \<open>no_step conflict (toS S)\<close> and
         inv: \<open>all_struct_inv\<^sub>\<T> S\<close> and
      solver: \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S)\<close>
  shows \<open>no_step conflict_opt (toS S)\<close> 
proof
  fix S'
  show \<open>\<not> conflict_opt (toS S) S'\<close>
  proof
    assume \<open>conflict_opt (toS S) S'\<close>
    then obtain C where 1: \<open>C \<in># conflicting_clss (toS S)\<close> and 
                        2: \<open>conflicting (toS S) = None\<close> and 
                        3: \<open>trail (toS S) \<Turnstile>as CNot C\<close> and
                        4: \<open>S' = update_conflicting (Some C) (reduce_trail_wrt_clause C (toS S))\<close>
      by (elim conflict_optE; auto simp: cdcl\<^sub>W_restart_mset_state_eq_eq )
    have \<open>do_conflict_opt_step \<T>_solver conflict_of S \<noteq> S\<close>
    proof(rule ccontr)
      assume \<open>\<not> do_conflict_opt_step \<T>_solver conflict_of S \<noteq> S\<close>
      then have \<open>do_conflict_opt_step \<T>_solver conflict_of S = S\<close> by auto
      then have \<open>(conflicting (toS S)) \<noteq> None \<or> (\<T>_solver (map lit_of (raw_trail S)) = None)\<close>
        unfolding do_conflict_opt_step_def 
        by (cases S; auto split: prod.splits; use 2 in auto; simp add: Let_def cdcl\<^sub>W_restart_mset_state)
      then show \<open>False\<close> proof (elim disjE)
        assume \<open>conflicting (toS S) \<noteq> None\<close>
        then show \<open>False\<close> using 2 by auto
      next
        assume none: \<open>\<T>_solver (map lit_of (raw_trail S)) = None\<close>
        have cons: \<open>consistent_interp (set (map lit_of (raw_trail S)))\<close> 
          using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def 
              cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def 
          by (cases S; auto simp: cdcl\<^sub>W_restart_mset_state; metis image_set lits_of_map_convert lits_of_def)
        have strange: \<open>cdcl\<^sub>W_restart_mset.no_strange_atm (abs_state (toS S))\<close>
          using inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def by auto
        have atms_trail: \<open>atm_of ` set (map lit_of (raw_trail S)) \<subseteq> atms_of_mm (mset (map mset (raw_init_clss S)))\<close>
          using strange unfolding cdcl\<^sub>W_restart_mset.no_strange_atm_def lits_of_def 
          by (force simp: cdcl\<^sub>W_restart_mset_state image_image)
        (*C is entailed by N + theory, this will lead to a contradiction with fact "3"*)
        have ent: \<open>(init_clss (toS S)) + (simple_clss_theory (init_clss (toS S))) \<Turnstile>pm C\<close> 
          using 1 set_mset_simple_clss_theory_mod_N
          by (auto simp: conflicting_clss_def theory_entailed_clauses_def simple_clss_theory_def)
        have atms_C: \<open>atms_of C \<subseteq> atm_of ` (set (map lit_of (raw_trail S)))\<close> using 3 inv 
          unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.no_strange_atm_def
          by (cases S ; auto simp: cdcl\<^sub>W_restart_mset_state ;metis cdcl\<^sub>W_restart_mset.in_atms_neg_defined lits_of_def) 

        (*No decision provides us with totality of the trail*)
        have atms: \<open>atms_of_mm (init_clss (toS S)) \<subseteq> atm_of ` lits_of_l (trail (toS S))\<close>
          by (rule no_decide_total[OF no_dec 2])
        then have \<open>atms_of_mm (mset (map mset (raw_init_clss S))) \<subseteq> atm_of ` set (map lit_of (raw_trail S))\<close>
          by (cases S) (simp add: cdcl\<^sub>W_restart_mset_state lits_of_def image_image)
        then have total: \<open>atm_of ` set (map lit_of (raw_trail S)) = atms_of_mm (mset (map mset (raw_init_clss S)))\<close>
          using atms_trail by auto 
        have tcons: \<open>set (map lit_of (raw_trail S)) \<Turnstile>\<^sub>\<T> P\<close>
          by (rule \<T>_solver_correctD2[OF solver cons total none])

        (*No conflict provides us with the satisfaction of N*)
        let ?raw_clss = \<open>raw_init_clss S @ raw_learned_clss S\<close>
        have \<open>do_conflict_step S = S\<close>
          using no_conf using do_conflict_step by blast
        then have \<open>find_conflict (raw_trail S) ?raw_clss = None\<close>
          using 2 by (metis (mono_tags, lifting) do_conflict_step_no_step find_conflict_None_no_confl raw_conflicting_noTrue_iff_toS state_conv)
        then have \<open>\<forall>D\<in>set ?raw_clss. \<not> raw_trail S \<Turnstile>as CNot (mset D)\<close>
          using find_conflict_None[of \<open>raw_trail S\<close> ?raw_clss] by auto
        then have \<open>\<forall>D\<in>set (raw_init_clss S). raw_trail S \<Turnstile>a (mset D)\<close>
        proof(intro ballI)
          fix D
          assume not_cnot: \<open>\<forall>D\<in>set (raw_init_clss S @ raw_learned_clss S). \<not> raw_trail S \<Turnstile>as CNot (mset D)\<close> and
                 D_in_init: \<open>D \<in> set (raw_init_clss S)\<close> 
          then have \<open>\<not> (\<forall>L\<in>#mset D. - L \<in> lits_of_l (raw_trail S))\<close>
            using true_annots_true_cls_def_iff_negation_in_model[of \<open>raw_trail S\<close> \<open>mset D\<close>] by auto
          then have \<open>(\<exists>L\<in>#mset D. L \<in> lits_of_l (raw_trail S))\<close>
            using total D_in_init
            by (metis (mono_tags, lifting) atm_of_in_atm_of_set_in_uminus imageI 
                  in_implies_atm_of_on_atms_of_ms list.set_map set_lit_of_is_lits_of_l set_mset_mset) 
          then show \<open>raw_trail S \<Turnstile>a mset D\<close>
            using true_annot_def true_cls_def by fastforce
        qed
        then have all_N: \<open>\<forall>D \<in># (init_clss (toS S)). (set (map lit_of (raw_trail S))) \<Turnstile> D\<close> 
          using init_clss_raw_init_clss
          by (metis (mono_tags, lifting) image_iff list.set_map set_lit_of_is_lits_of_l set_mset_mset true_annot_def) 

        (*Furthermore, we satisfy all theory lemmas*)
        have all_T: \<open>\<forall> D\<in># simple_clss_theory (init_clss (toS S)). (set (map lit_of (raw_trail S))) \<Turnstile> D\<close>
          unfolding set_mset_simple_clss_theory proof (intro ballI)
          fix D
          assume D_in_simple: \<open>D \<in> {C \<in> simple_clss (atms_of_mm (init_clss (toS S))). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}}\<close>
          then have tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#D#}\<close> by auto
          have \<open>atms_of D \<subseteq> (atms_of_mm (init_clss (toS S)))\<close> using D_in_simple 
            by (auto simp: simple_clss_def)
          then have atms_D: \<open>atms_of D \<subseteq> atm_of ` (set (map lit_of (raw_trail S)))\<close> 
            using total init_clss_raw_init_clss by metis 
          then show \<open>set (map lit_of (raw_trail S)) \<Turnstile> D\<close>
            using theory_model_sound[OF tcons tent atms_D] by auto 
        qed

        (*By the entailment the trail must satisfy C*)
        have C_sat: \<open>(set (map lit_of (raw_trail S))) \<Turnstile> C\<close>
          using ent unfolding true_clss_cls_def 
        proof (elim allE[of _ \<open>set (map lit_of (raw_trail S))\<close>] impE)  
          show \<open>total_over_m (set (map lit_of (raw_trail S))) (set_mset (init_clss (toS S) + simple_clss_theory (init_clss (toS S))) \<union> {C})\<close>
            using total atms_of_mm_simple_clss_theory_subset[of \<open>init_clss (toS S)\<close>] atms_C
                  init_clss_raw_init_clss[of S] by (simp add: total_over_m_alt_def total_over_set_alt_def atms_of_s_def)
          show \<open>consistent_interp (set (map lit_of (raw_trail S)))\<close>
            using cons by auto
          show \<open>set (map lit_of (raw_trail S)) \<Turnstile>sm init_clss (toS S) + simple_clss_theory (init_clss (toS S))\<close>
            using all_N all_T true_clss_def by fastforce 
        next
          assume \<open>set (map lit_of (raw_trail S)) \<Turnstile> C\<close>
          then show ?thesis by auto
        qed
        (*However, now we have that the trail must satisfy C and \<not>C*)
          then show \<open>False\<close> 
            using 3 cons
            by (cases S; auto simp: cdcl\<^sub>W_restart_mset_state; 
                         simp add: consistent_CNot_not lits_of_def true_annots_true_cls;
            use C_sat in auto)
      qed
    qed
    then show \<open>False\<close>
      using assms by auto
  qed
qed

lemma do_cdcl\<^sub>\<T>_step_no:
  assumes inv: \<open>all_struct_inv\<^sub>\<T> S\<close> and
       solver: \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S)\<close> and
           st: \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S = S\<close>
         shows \<open>no_step cdcl_bnb_stgy (toS S)\<close>
proof -
  have d_no: \<open>(do_conflict_step S = S)\<close>  
                  \<open>(do_propagate_step S = S)\<close>  
                  \<open>(do_skip_step S = S)\<close> 
                  \<open>(do_resolve_step S = S)\<close>  
                  \<open>(do_backtrack_step S = S)\<close>  
                  \<open>(do_decide_step S = S)\<close>  
                  \<open>(do_conflict_opt_step \<T>_solver decision_conflict S = S)\<close>
    using st unfolding do_cdcl\<^sub>\<T>_step_def
    by (auto simp: Let_def split: if_split_asm)
  show ?thesis
  proof
    fix S'
    show \<open>\<not> cdcl_bnb_stgy (toS S) S'\<close>
    proof
      assume H: \<open>cdcl_bnb_stgy (toS S) S'\<close>
      then show \<open>False\<close>    
      proof (cases rule: cdcl_bnb_stgy.cases)      
        case cdcl_bnb_other'
        then show ?thesis proof (cases rule: ocdcl\<^sub>W_o_all_rules_induct)    
          case (decide T)
          then show ?thesis using do_decide_step_no[OF d_no(6)] by blast
        next       
          case (backtrack T)
          then show ?thesis using do_obacktrack_step_no[OF d_no(5) inv] backtrack
              do_skip_step_no[OF d_no(3)] do_resolve_step_no[OF d_no(4)]
            by blast
        next        
          case (skip T)
          then show ?thesis using do_skip_step_no[OF d_no(3)] by blast
        next       
          case (resolve T)
          then show ?thesis using do_resolve_step_no[OF d_no(4)] by blast
        qed
      qed (use do_decide_step_no[OF d_no(6)] H inv solver st d_no 
       in \<open>blast dest: do_conflict_step_no_step do_propagate_step_no_step do_conflict_opt_step_no\<close>)+
    qed
  qed
qed

lemma do_cdcl\<^sub>\<T>_step_inv:
  assumes step: \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S = S'\<close> and 
           inv: \<open>inv\<^sub>\<T> S\<close> and 
        solver: \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S)\<close>
      shows \<open>inv\<^sub>\<T> S'\<close>
proof (cases \<open>S = S'\<close>)
  case True
  then show ?thesis using assms by auto
next
  case False
  have stgy: \<open>stgy_step\<^sub>\<T> S S'\<close>
    using do_cdcl\<^sub>\<T>_step_stgy assms False by fastforce 
  have smaller: \<open>no_smaller_propa (toS S')\<close>
    using stgy cdcl_bnb_stgy_no_smaller_propa assms by auto
  have bnb_step: \<open>cdcl_bnb (toS S) (toS S')\<close>
    using stgy cdcl_bnb_stgy_cdcl_bnb by auto
  have struct: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state (toS S'))\<close>
    using bnb_step cdcl_bnb_stgy_all_struct_inv inv by auto
  have \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state (toS S'))\<close>
    using inv bnb_step cdcl_bnb_cdcl\<^sub>W_learned_clauses_entailed_by_init by auto  
  then show ?thesis
    using smaller struct by auto
qed

lemma cdcl\<^sub>\<T>_is_wf:
  shows \<open>wf {(S', S). (toS S', toS S) \<in> {(T, S). cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S) \<and> no_smaller_propa S \<and> cdcl_bnb_stgy S T}}\<close>
  using wf_if_measure_f[OF wf_cdcl\<^sub>\<T>, of \<open>toS\<close>] by auto

lemma cdcl\<^sub>\<T>_partial_wf_induct:
  assumes stateS: \<open>S = (M, N, U, E)\<close> and
          stateS': \<open>S'' = (M', N', U', E')\<close> and
              inv: \<open>inv\<^sub>\<T> S\<close> and
           solver: \<open>\<T>_solver_correct \<T>_solver N\<close> and
              run: \<open>cdcl\<^sub>\<T>_partial \<T>_solver S = S''\<close>
            shows \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S'' = S'' \<and> (cdcl_bnb_stgy\<^sup>*\<^sup>* (toS S) (toS S'')) \<and> N = N' \<and> inv\<^sub>\<T> S''\<close>
  using cdcl\<^sub>\<T>_is_wf stateS inv run
proof (induction S arbitrary: M U E rule: wf_induct_rule)
  case (less S)
  then show ?case proof (cases \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S = S\<close>)
    case True
    then have \<open>cdcl\<^sub>\<T>_partial \<T>_solver S = S\<close>
      by (simp add: cdcl\<^sub>\<T>_partial.simps)
    then show ?thesis using less True stateS' by auto
  next
    case False
    then obtain S' where T_step: \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S = S'\<close> by auto
    then have inv_S': \<open>inv\<^sub>\<T> S'\<close> and
                step: \<open>stgy_step\<^sub>\<T> S S'\<close> and
                sndN: \<open>raw_init_clss S = raw_init_clss S'\<close>
    proof -
      show \<open>inv\<^sub>\<T> S'\<close> using do_cdcl\<^sub>\<T>_step_inv[OF T_step less(3)]
        by (simp add: less.prems(1) solver) 
      show \<open>stgy_step\<^sub>\<T> S S'\<close>
      proof -
        have h1: \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S)\<close>
          by (simp add: less.prems(1) solver) 
        show ?thesis using do_cdcl\<^sub>\<T>_step_stgy[OF less(3) h1]
          using False T_step by auto 
      qed
      show \<open>raw_init_clss S = raw_init_clss S'\<close> using snd_do_cdcl\<^sub>\<T>_step[of \<T>_solver S, symmetric]
        by (simp add: T_step) 
    qed
    then have wf_step: \<open>(S', S) \<in> {(S', S). (toS S', toS S) \<in> {(T, S). cdcl\<^sub>W_all_struct_inv (abs_state S) \<and> no_smaller_propa S \<and> cdcl_bnb_stgy S T}}\<close>
      by (simp add: less.prems(2))
    have H: \<open>cdcl\<^sub>\<T>_partial \<T>_solver S' = S''\<close>
          using cdcl\<^sub>\<T>_partial.simps[of \<T>_solver S] False T_step less.prems(3)
          by auto      
    have \<open>raw_init_clss S' = N\<close>
      using less.prems(1) sndN by auto 
    then obtain M'' U'' E'' where pair: \<open>S' = (M'', N, U'', E'')\<close>
      using state_conv by blast 
    show ?thesis using  less(1)[OF wf_step pair inv_S' H]
      using T_step less.prems(3) step
      by (meson converse_rtranclp_into_rtranclp) 
  qed
qed

lemma init\<^sub>\<T>_inv\<^sub>\<T>:
  assumes \<open>\<forall>C \<in> set N. distinct C\<close> 
  shows \<open>inv\<^sub>\<T> ([], N, [], None)\<close>
proof(intro conjI)
  have init: \<open>(toS ([], N, [], None)) = (init_state (clss_of N))\<close> 
    by (simp add: init_state.simps) 
  have \<open>distinct_mset_mset (clss_of N)\<close> using assms
    by (simp add: distinct_mset_set_distinct)
  then show \<open>all_struct_inv\<^sub>\<T> ([], N, [], None)\<close> using all_struct_inv_init init
    by auto 
next
  show \<open>no_smaller_propa (toS ([], N, [], None))\<close>
    unfolding no_smaller_propa_def by (simp add: trail.simps)
next
  show \<open>cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state (toS ([], N, [], None)))\<close>
    unfolding cdcl\<^sub>W_learned_clauses_entailed_by_init_def by (simp add: learned_clss.simps)
qed

subsubsection \<open>Soundness\<close>

theorem cdcl\<^sub>\<T>_partial_correct:
  assumes run: \<open>cdcl\<^sub>\<T>_partial \<T>_solver ([], N, [], None) = S'\<close> and
         dist: \<open>\<forall>C \<in> set N. distinct C\<close> and
       solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>(conflicting (toS S') = Some {#} \<and> unsatisfiable\<^sub>\<T> (set_mset (clss_of N))) \<or>
         (conflicting (toS S') = None \<and> trail (toS S') \<Turnstile>asm clss_of N \<and>
          lits_of_l (trail (toS S')) \<Turnstile>\<^sub>\<T> P \<and> satisfiable\<^sub>\<T> (set_mset (clss_of N)))\<close>
proof -
  obtain M' N' U' E' where state': \<open>S' = (M', N', U', E')\<close> by (cases S')
  have init_inv: \<open>inv\<^sub>\<T> ([], N, [], None)\<close> by (rule init\<^sub>\<T>_inv\<^sub>\<T>[OF dist])
  have init: \<open>(toS ([], N, [], None)) = (init_state (clss_of N))\<close>
    by (simp add: init_state.simps) 
  have fin: \<open>do_cdcl\<^sub>\<T>_step \<T>_solver S' = S'\<close> and 
 step_star: \<open>cdcl_bnb_stgy\<^sup>*\<^sup>* (toS ([], N, [], None)) (toS S')\<close> and 
       NN': \<open>N = N'\<close> and 
      inv': \<open>inv\<^sub>\<T> S'\<close>
      using cdcl\<^sub>\<T>_partial_wf_induct[OF _ state' init_inv solver run]
      by blast+
    have struct': \<open>all_struct_inv\<^sub>\<T> S'\<close> using inv' by blast
    have \<open>raw_init_clss ([], N, [], None) = raw_init_clss S'\<close>
      by (simp add: NN' state') 
    then have \<open>\<T>_solver_correct \<T>_solver (raw_init_clss S')\<close>
      using solver by auto 
    then have no: \<open>no_step cdcl_bnb_stgy (toS S')\<close>
      using do_cdcl\<^sub>\<T>_step_no[OF struct'] fin by auto 
  have f: \<open>full cdcl_bnb_stgy (toS ([], N, [], None)) (toS S')\<close>
    using step_star no by (metis (mono_tags, lifting) no_step_full_iff_eq rtranclp_fullI) 
  have d: \<open>distinct_mset_mset (clss_of N)\<close>
    by (simp add: dist distinct_mset_set_distinct) 
  show ?thesis using f cdcl\<^sub>\<T>_sound[OF _ d] using init by auto 
qed

lemma sat_remdups_iff: \<open>I \<Turnstile>sm clss_of N \<longleftrightarrow> I \<Turnstile>sm clss_of (map remdups N)\<close>
  by auto

lemma atms_of_mm_clss_of_remdups:
  \<open>atms_of_mm (clss_of (map remdups N)) = atms_of_mm (clss_of N)\<close>
  by (auto simp: atms_of_ms_def atms_of_def)

lemma \<T>_solver_sound_remdups:
  assumes \<open>\<T>_solver_sound \<T>_solver N\<close>
  shows \<open>\<T>_solver_sound \<T>_solver (map remdups N)\<close>
  using assms unfolding \<T>_solver_sound_def atms_of_mm_clss_of_remdups by auto

lemma \<T>_solver_complete_remdups:
  assumes \<open>\<T>_solver_complete \<T>_solver N\<close>
  shows \<open>\<T>_solver_complete \<T>_solver (map remdups N)\<close>
  using assms unfolding \<T>_solver_complete_def atms_of_mm_clss_of_remdups by auto

lemma \<T>_solver_correct_remdups:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>\<T>_solver_correct \<T>_solver (map remdups N)\<close>
  using assms by (auto simp: \<T>_solver_complete_remdups \<T>_solver_correct_def \<T>_solver_sound_remdups)

corollary run_cdcl\<^sub>\<T>_partial_correct:
  assumes run: \<open>run_cdcl\<^sub>\<T>_partial \<T>_solver N = S'\<close> and
       solver: \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>(conflicting (toS S') = Some {#} \<and> unsatisfiable\<^sub>\<T> (set_mset (clss_of N))) \<or>
         (conflicting (toS S') = None \<and> trail (toS S') \<Turnstile>asm (clss_of N) \<and>
          lits_of_l (trail (toS S')) \<Turnstile>\<^sub>\<T> P \<and> satisfiable\<^sub>\<T> (set_mset (clss_of N)))\<close>
proof -
  have run_init: \<open>cdcl\<^sub>\<T>_partial \<T>_solver ([], map remdups N, [], None) = S'\<close>
    using run by (auto simp: run_cdcl\<^sub>\<T>_partial_def)
  have dist: \<open>\<forall>C \<in> set (map remdups N). distinct C\<close> by auto
  have sat_t_iff: \<open>(satisfiable\<^sub>\<T> (set_mset (clss_of N))) \<longleftrightarrow> (satisfiable\<^sub>\<T> (set_mset (clss_of (map remdups N))))\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
    unfolding satisfiable\<^sub>\<T>_def using sat_remdups_iff atms_of_mm_clss_of_remdups by metis
  show ?thesis
    using cdcl\<^sub>\<T>_partial_correct[OF run_init dist \<T>_solver_correct_remdups[of \<T>_solver N]]
    sat_remdups_iff sat_t_iff
    using solver by (metis true_annots_true_cls) 
qed

end

(*Code gen test for partial function*)
export_code cdcl\<^sub>\<T>_partial in Haskell
export_code run_cdcl\<^sub>\<T>_partial in Haskell

end