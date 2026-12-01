theory CDCL_T
imports CDCL.CDCL_W CDCL_W_Bound CDCL.CDCL_W_Implementation
begin

locale theory_context =
  fixes
    P :: \<open>'p\<close> and
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_check           :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50)

assumes
    theory_model_sound: \<open>I \<Turnstile>\<^sub>\<T> P \<Longrightarrow> P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<Longrightarrow> atms_of C \<subseteq> atm_of ` I \<Longrightarrow> I \<Turnstile> C\<close> and
    theory_model_found_or_conflict: \<open>consistent_interp I \<Longrightarrow> atm_of ` I = atms_of_mm N \<Longrightarrow> I \<Turnstile>sm N 
      \<Longrightarrow> I \<Turnstile>\<^sub>\<T> P \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> C \<in> simple_clss (atm_of ` I))\<close> and
    theory_extendable: \<open>consistent_interp I \<Longrightarrow> atm_of ` I \<subseteq> atms_of_mm N \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> P \<Longrightarrow> \<exists>J. J  \<Turnstile>\<^sub>\<T> P \<and>  I \<subseteq> J \<and> atm_of ` J = atms_of_mm N \<and> consistent_interp J\<close>
begin

definition simple_clss_theory :: \<open>'v clauses \<Rightarrow> 'v clauses\<close> where
  \<open>simple_clss_theory N = mset_set {C \<in> simple_clss (atms_of_mm N). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}}\<close>

lemma simple_clss_theory_finite: \<open>finite ({C \<in> simple_clss (atms_of_mm N). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}})\<close>
  by (simp add: simple_clss_finite)
  
lemma simple_clss_theory_distinct_mset: \<open>distinct_mset (simple_clss_theory N)\<close>
  by (simp add: simple_clss_theory_def)

lemma simple_clss_theory_distinct_mset_mset: \<open>distinct_mset_mset (simple_clss_theory N)\<close>
  apply (simp add: simple_clss_theory_def simple_clss_def)
  by (metis (no_types, lifting) distinct_mset_set_def finite_set_mset_mset_set in_multiset_nempty mem_Collect_eq mset_set.infinite) 
  
lemma set_mset_simple_clss_theory:
  \<open>set_mset (simple_clss_theory N) = {C \<in> simple_clss (atms_of_mm N). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}}\<close>
  by (auto simp: simple_clss_finite simple_clss_theory_def simple_clss_theory_distinct_mset)

lemma atms_of_mm_simple_clss_theory_subset:
  \<open>atms_of_mm (simple_clss_theory N) \<subseteq> atms_of_mm N\<close>
  by (auto simp: set_mset_simple_clss_theory simple_clss_def atms_of_ms_def)

definition state\<^sub>\<T> where
\<open>state\<^sub>\<T> S = (raw_trail S, raw_init_clss S, raw_learned_clss S, raw_conflicting S, (), ())\<close>

definition weight\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state \<Rightarrow> unit\<close> where
  \<open>weight\<^sub>\<T> S = ()\<close>

sublocale conflict_driven_clause_learning_with_adding_init_clause_bound\<^sub>W_no_state
  \<open>(=)\<close> \<open>state\<^sub>\<T>\<close> 
  \<open>raw_trail\<close> \<open>raw_init_clss\<close> \<open>raw_learned_clss\<close> \<open>raw_conflicting\<close>
  \<open>\<lambda>L (M, S). (L # M, S)\<close>
  \<open>\<lambda>(M, S). (tl M, S)\<close>
  \<open>\<lambda>C (M, N, U, S). (M, N, add_mset C U, S)\<close>
  \<open>\<lambda>C (M, N, U, S). (M, removeAll_mset C N, removeAll_mset C U, S)\<close>
  \<open>\<lambda>D (M, N, U, _). (M, N, U, D)\<close>
  \<open>\<lambda>N. ([], N, {#}, None)\<close>
  \<open>\<lambda>N _. simple_clss_theory N\<close>
  \<open>weight\<^sub>\<T>\<close>
  by (unfold_locales) (auto simp: state\<^sub>\<T>_def)

sublocale conflict_driven_clause_learning_with_adding_init_clause_bound\<^sub>W_ops
  \<open>(=)\<close> \<open>state\<^sub>\<T>\<close> 
  \<open>raw_trail\<close> \<open>raw_init_clss\<close> \<open>raw_learned_clss\<close> \<open>raw_conflicting\<close>
  \<open>\<lambda>L (M, S). (L # M, S)\<close>
  \<open>\<lambda>(M, S). (tl M, S)\<close>
  \<open>\<lambda>C (M, N, U, S). (M, N, add_mset C U, S)\<close>
  \<open>\<lambda>C (M, N, U, S). (M, removeAll_mset C N, removeAll_mset C U, S)\<close>
  \<open>\<lambda>D (M, N, U, _). (M, N, U, D)\<close>
  \<open>\<lambda>N. ([], N, {#}, None)\<close>
  \<open>\<lambda>N _. simple_clss_theory N\<close>
  \<open>weight\<^sub>\<T>\<close>
  apply (unfold_locales)
  subgoal by (auto simp: state\<^sub>\<T>_def)
  subgoal by (simp add: atms_of_mm_simple_clss_theory_subset conflicting_clss_def) 
  subgoal unfolding conflicting_clss_def using simple_clss_theory_distinct_mset_mset by auto
  done

declare state_simp[simp del]
declare
  conflicting_clause_state_eq[simp del]
  state_eq_weight[simp del]
  state_eq_init_clss_abs_state[simp del]

thm full_cdcl_bnb_final_state_conclusive
thm conflict_opt.simps
thm abs_state_def

(* Different invariant types
cdcl\<^sub>W_all_struct_inv:
  \<triangleright> cdcl\<^sub>W_all_struct_inv S
  \<triangleright> no_strange_atm S
  \<triangleright> cdcl\<^sub>W_M_level_inv S
  \<triangleright> (\<forall>s \<in># learned_clss S. \<not>tautology s)
  \<triangleright> distinct_cdcl\<^sub>W_state S
  \<triangleright> cdcl\<^sub>W_conflicting S
  \<triangleright> all_decomposition_implies_m (clauses S) (get_all_ann_decomposition (trail S))
  \<triangleright> cdcl\<^sub>W_learned_clause S

definition cdcl_bnb_stgy_inv :: \<open>'st \<Rightarrow> bool\<close> 
  \<triangleright> conflict_is_false_with_level S \<and> 
  \<triangleright> no_smaller_confl S

definition cdcl\<^sub>W_learned_clauses_entailed_by_init where 
  \<triangleright> init_clss S \<Turnstile>psm learned_clss S\<close>

*)

definition satisfiable\<^sub>\<T> :: \<open>'v clause set \<Rightarrow> bool\<close> where
  \<open>satisfiable\<^sub>\<T> N \<longleftrightarrow>
     (\<exists>I. I \<Turnstile>s N \<and> I \<Turnstile>\<^sub>\<T> P \<and> consistent_interp I \<and> (atm_of ` I) = (atms_of_ms N))\<close>

abbreviation unsatisfiable\<^sub>\<T> :: "'v clause set \<Rightarrow> bool" where
  "unsatisfiable\<^sub>\<T> CC \<equiv> \<not> satisfiable\<^sub>\<T> CC"

lemma unsat_with_lemmas_not_satisfiable\<^sub>\<T>:
  assumes
    A1: \<open>unsatisfiable (set_mset (N + simple_clss_theory N))\<close>
  shows \<open>\<not> satisfiable\<^sub>\<T> (set_mset N)\<close>
proof
  let ?N' = \<open>set_mset N\<close>
  assume sat: \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
  then obtain I where sat: \<open>I \<Turnstile>s ?N'\<close> 
                and check: \<open>I \<Turnstile>\<^sub>\<T> P\<close> 
                 and cons: \<open>consistent_interp I\<close> 
                 and atms: \<open>(atm_of ` I) = (atms_of_ms ?N')\<close>
    by (auto simp: satisfiable\<^sub>\<T>_def)
  then obtain C where C: \<open>C \<in> (set_mset (N + simple_clss_theory N))\<close> 
                  and conf: \<open>\<not> (I \<Turnstile> C)\<close>
                  and mutual: \<open>C \<in># N \<or> C \<in># simple_clss_theory N\<close>
    using assms by (meson satisfiable_carac true_clss_def union_iff) 
  then show \<open>False\<close>
  proof (elim disjE) \<comment> \<open>Our conflict is either in N or a theory lemma\<close>
    assume \<open>\<not> I \<Turnstile> C\<close> and \<open>C \<in># N\<close>
    then show \<open>False\<close> \<comment> \<open>A propositional conflict in N closes immediately\<close>
      using sat true_clss_def by blast 
  next
    assume cnot: \<open>\<not> I \<Turnstile> C\<close> and simple: \<open>C \<in># simple_clss_theory N\<close>
    then have tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {# C #}\<close>
      using set_mset_simple_clss_theory by auto
    then show \<open>False\<close> \<comment> \<open>A theory lemma conflict closes by new locale assumption\<close>
      using cnot theory_model_sound[OF check tent] atms
          set_mset_simple_clss_theory simple simple_clssE by fastforce 
  qed
qed

lemma theory_conflict_trail:
  assumes cons: \<open>consistent_interp (lits_of_l M)\<close> and conf: \<open>\<not> lits_of_l M \<Turnstile>\<^sub>\<T> P\<close>
  obtains C where \<open>(M \<Turnstile>as CNot C)\<close> \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#})\<close> \<open>(C \<in> simple_clss (atm_of ` lits_of_l M))\<close>
  using assms proof - \<comment> \<open>We can use the locale assumption to obtain the conflict for a suitable N\<close>
  let ?N = \<open>mset (map (\<lambda>L. {#lit_of L#}) M)\<close> \<comment> \<open>Our N are the units on the trail\<close>
  have atms: \<open>(atm_of ` (lits_of_l M)) = (atms_of_mm ?N)\<close> by auto
  have ent: \<open>lits_of_l M \<Turnstile>sm ?N\<close> by (auto simp: true_clss_def lits_of_def)
  obtain D where \<open>(lits_of_l M) \<Turnstile>s CNot D\<close> \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#D#}\<close> \<open>D \<in> simple_clss (atm_of ` (lits_of_l M))\<close>
    using theory_model_found_or_conflict[OF cons atms ent] conf by blast
  then show ?thesis
    using that unfolding true_annots_true_cls by blast
qed

(*LOOPS without explicit weight definition due to unit: weight_cons_trail*)
(*[[simp_trace, simp_trace_depth_limit = 3]]*)
lemma abs_state_helper: \<open>abs_state ([], N, {#}, None) = ([], N + simple_clss_theory N, {#}, None)\<close>
  unfolding abs_state_def by (auto simp: conflicting_clss_def)
  

lemma all_struct_inv_init:
  assumes \<open>distinct_mset_mset N\<close>
  shows \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state ([], N, {#}, None))\<close>
  unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def abs_state_helper
  apply auto
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.no_strange_atm_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.no_strange_atm_def cdcl\<^sub>W_restart_mset_state)
  subgoal using assms simple_clss_theory_distinct_mset_mset by (auto simp: cdcl\<^sub>W_restart_mset.distinct_cdcl\<^sub>W_state_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_conflicting_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clause_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clause_def cdcl\<^sub>W_restart_mset.reasons_in_clauses_def cdcl\<^sub>W_restart_mset_state)
  done

lemma bnb_stgy_inv_init: \<open>cdcl_bnb_stgy_inv ([], N, {#}, None)\<close>
  unfolding cdcl_bnb_stgy_inv_def conflict_is_false_with_level_def by auto

lemma learned_clauses_entailed_init: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state ([], N, {#}, None))\<close>
  by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init_def)

thm full_cdcl_bnb_final_state_conclusive

(*
  Predicates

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

inductive_cases obacktrackE: \<open>obacktrack S T\<close>

inductive cdcl_bnb_bj :: \<open>'st \<Rightarrow> 'st \<Rightarrow> bool\<close> where
skip: \<open>skip S S' \<Longrightarrow> cdcl_bnb_bj S S'\<close> |
resolve: \<open>resolve S S' \<Longrightarrow> cdcl_bnb_bj S S'\<close> |
backtrack: \<open>obacktrack S S' \<Longrightarrow> cdcl_bnb_bj S S'\<close>

inductive_cases cdcl_bnb_bjE: \<open>cdcl_bnb_bj S T\<close>

inductive ocdcl\<^sub>W_o :: \<open>'st \<Rightarrow> 'st \<Rightarrow> bool\<close> for S :: 'st where
decide: \<open>decide S S' \<Longrightarrow> ocdcl\<^sub>W_o S S'\<close> |
bj: \<open>cdcl_bnb_bj S S' \<Longrightarrow> ocdcl\<^sub>W_o S S'\<close>

inductive cdcl_bnb :: \<open>'st \<Rightarrow> 'st \<Rightarrow> bool\<close> for S :: 'st where
cdcl_conflict: \<open>conflict S S' \<Longrightarrow> cdcl_bnb S S'\<close> |
cdcl_propagate: \<open>propagate S S' \<Longrightarrow> cdcl_bnb S S'\<close> |
cdcl_conflict_opt: \<open>conflict_opt S S' \<Longrightarrow> cdcl_bnb S S'\<close> |
cdcl_other': \<open>ocdcl\<^sub>W_o S S' \<Longrightarrow> cdcl_bnb S S'\<close>

inductive cdcl_bnb_stgy :: \<open>'st \<Rightarrow> 'st \<Rightarrow> bool\<close> for S :: 'st where
cdcl_bnb_conflict: \<open>conflict S S' \<Longrightarrow> cdcl_bnb_stgy S S'\<close> |
cdcl_bnb_propagate: \<open>propagate S S' \<Longrightarrow> cdcl_bnb_stgy S S'\<close> |
cdcl_bnb_conflict_opt: \<open>conflict_opt S S' \<Longrightarrow> cdcl_bnb_stgy S S'\<close> |
cdcl_bnb_other': \<open>ocdcl\<^sub>W_o S S' \<Longrightarrow> no_confl_prop_impr S \<Longrightarrow> cdcl_bnb_stgy S S'\<close>

*)

theorem cdcl\<^sub>\<T>_final_state:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and 
          distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory N))) \<or> 
          (conflicting T = None \<and> trail T \<Turnstile>asm N + simple_clss_theory N \<and> consistent_interp (lits_of_l (trail T)))\<close>
  using full_cdcl_bnb_final_state_conclusive[OF full all_struct_inv_init bnb_stgy_inv_init learned_clauses_entailed_init]
  using conflicting_clss_def distinct init_state_clss by (metis (mono_tags, lifting) conflicting.simps state_conv trail.simps) 
  
theorem cdcl\<^sub>\<T>_sound:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(conflicting T = Some {#} \<and> unsatisfiable\<^sub>\<T> (set_mset N)) \<or>
         (conflicting T = None \<and> trail T \<Turnstile>asm N \<and> lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P \<and>
          satisfiable\<^sub>\<T> (set_mset N))\<close> (is \<open>?A \<or> ?B\<close>)
proof -
  have H: \<open>(conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory N))) \<or> 
          (conflicting T = None \<and> trail T \<Turnstile>asm N + simple_clss_theory N \<and> consistent_interp (lits_of_l (trail T)))\<close> (is \<open>?C \<or> ?D\<close>)
    by (rule cdcl\<^sub>\<T>_final_state[OF full distinct])
  have atms: \<open>atm_of ` lits_of_l (trail T) \<subseteq> atms_of_mm N\<close>
    sorry
  have \<open>?A\<close> if I1: \<open>?C\<close>
    using unsat_with_lemmas_not_satisfiable\<^sub>\<T>[of N] I1 by auto
  moreover have \<open>?B\<close> if I2: \<open>?D\<close>
  proof -
    have asm: \<open>(trail T) \<Turnstile>asm N\<close>
      using that by auto 
    then have cons: \<open>consistent_interp (lits_of_l (trail T))\<close> and 
               sat: \<open>(lits_of_l (trail T)) \<Turnstile>sm N\<close>
      by (auto simp: that true_annots_true_cls) 
    have check: \<open>lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P\<close>
    proof (rule ccontr)
      assume incons: \<open>\<not> (lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P )\<close>
      then obtain C where conflict: \<open>trail T \<Turnstile>as CNot C\<close>
      and ent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}\<close>
      and simple: \<open>C \<in> simple_clss (atm_of ` lits_of_l (trail T))\<close>
        using theory_conflict_trail I2 by blast 
      have \<open>C \<in># simple_clss_theory N\<close>
        unfolding simple_clss_theory_def using simple_clss_mono[OF atms]
        using ent simple simple_clss_theory_finite by auto  
      then have \<open>lits_of_l (trail T) \<Turnstile> C\<close>
        using I2 by (metis true_annot_def true_annots_def union_iff) 
      then show \<open>False\<close>
        using consistent_CNot_not local.conflict that true_annots_true_cls by auto
    qed
    have saT: \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
    proof -
      obtain J where check: \<open>J \<Turnstile>\<^sub>\<T> P\<close>
      and extends: \<open>lits_of_l (trail T) \<subseteq> J\<close>
      and total: \<open>atm_of ` J = atms_of_mm N\<close>
      and consistent: \<open>consistent_interp J\<close>
        using theory_extendable[OF cons atms check] by auto
      then show ?thesis unfolding satisfiable\<^sub>\<T>_def
        using sat by (meson true_clss_mono_left)     
    qed
    then show ?thesis
      by (simp add: asm check that)
  qed
  ultimately show ?thesis
    using H by auto
qed

(*Not important, just experimenting to match the shape of my dpll\<^sub>\<T>_sound and perhaps factor out
  some proofs*)
corollary
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>((trail T) \<Turnstile>asm N \<and> lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P) \<longleftrightarrow> satisfiable\<^sub>\<T> (set_mset N)\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
  sorry


end

end