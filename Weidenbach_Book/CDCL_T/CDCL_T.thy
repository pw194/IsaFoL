theory CDCL_T
  imports CDCL_W_Bound
begin

locale theory_context =
  fixes
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_check           :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and
    P :: \<open>'p\<close>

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

end

locale conflict_driven_clause_learning\<^sub>\<T> =
  state\<^sub>W
    state_eq state
    \<comment> \<open>functions for the state:\<close>
      \<comment> \<open>access functions:\<close>
    trail init_clss learned_clss conflicting
      \<comment> \<open>changing state:\<close>
    cons_trail tl_trail add_learned_cls remove_cls
    update_conflicting

      \<comment> \<open>get state:\<close>
    init_state +
  theory_context theory_entails_set theory_entails P
  for
    state_eq :: \<open>'st \<Rightarrow> 'st \<Rightarrow> bool\<close> (infix \<open>\<sim>\<close> 50) and
    state :: \<open>'st \<Rightarrow> ('v, 'v clause) ann_lits \<times> 'v clauses \<times> 'v clauses \<times> 'v clause option \<times>
      unit \<times> 'b\<close> and
    trail :: \<open>'st \<Rightarrow> ('v, 'v clause) ann_lits\<close> and
    init_clss :: \<open>'st \<Rightarrow> 'v clauses\<close> and
    learned_clss :: \<open>'st \<Rightarrow> 'v clauses\<close> and
    conflicting :: \<open>'st \<Rightarrow> 'v clause option\<close> and

    cons_trail :: \<open>('v, 'v clause) ann_lit \<Rightarrow> 'st \<Rightarrow> 'st\<close> and
    tl_trail :: \<open>'st \<Rightarrow> 'st\<close> and
    add_learned_cls :: \<open>'v clause \<Rightarrow> 'st \<Rightarrow> 'st\<close> and
    remove_cls :: \<open>'v clause \<Rightarrow> 'st \<Rightarrow> 'st\<close> and
    update_conflicting :: \<open>'v clause option \<Rightarrow> 'st \<Rightarrow> 'st\<close> and

    init_state :: \<open>'v clauses \<Rightarrow> 'st\<close> and
    theory_entails_set :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_entails :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and 
    P :: \<open>'p\<close>
begin

definition theory_entailed_clauses :: \<open>'v clauses \<Rightarrow> unit \<Rightarrow> 'v clauses\<close> where
  \<open>theory_entailed_clauses N _ = simple_clss_theory N\<close>

definition weight\<^sub>\<T> :: \<open>'st \<Rightarrow> unit\<close> where
  \<open>weight\<^sub>\<T> S = ()\<close>

sublocale conflict_driven_clause_learning_with_adding_init_clause_bound\<^sub>W_no_state where
  state_eq = state_eq and
  state = state and
  trail = trail and
  init_clss = init_clss and
  learned_clss = learned_clss and
  conflicting = conflicting and
  cons_trail = cons_trail and
  tl_trail = tl_trail and
  add_learned_cls = add_learned_cls and
  remove_cls = remove_cls and
  update_conflicting = update_conflicting and
  init_state = init_state and
  conflicting_clauses = theory_entailed_clauses and
  weight = weight\<^sub>\<T>
  by unfold_locales

lemma atms_of_conflicting_clss: \<open>atms_of_mm (conflicting_clss S) \<subseteq> atms_of_mm (init_clss S)\<close> 
  unfolding conflicting_clss_def theory_entailed_clauses_def
  by (simp add: atms_of_mm_simple_clss_theory_subset)

lemma distinct_mset_mset_conflicting_clss: \<open>distinct_mset_mset (conflicting_clss S)\<close>
  unfolding conflicting_clss_def theory_entailed_clauses_def
  by (simp add: simple_clss_theory_distinct_mset_mset)

sublocale conflict_driven_clause_learning_with_adding_init_clause_bound\<^sub>W_ops where
  state_eq = state_eq and
  state = state and
  trail = trail and
  init_clss = init_clss and
  learned_clss = learned_clss and
  conflicting = conflicting and
  cons_trail = cons_trail and
  tl_trail = tl_trail and
  add_learned_cls = add_learned_cls and
  remove_cls = remove_cls and
  update_conflicting = update_conflicting and
  init_state = init_state and
  conflicting_clauses = theory_entailed_clauses and
  weight = weight\<^sub>\<T>
  apply unfold_locales
  apply (auto simp: atms_of_conflicting_clss distinct_mset_mset_conflicting_clss)
  unfolding additional_info_def additional_info'_def
  by (auto split: prod.splits)

(*----------------------------------------Proofs--------------------------------------------------*)

thm full_cdcl_bnb_final_state_conclusive
thm conflict_opt.simps
thm abs_state_def

lemma abs_state_helper: \<open>abs_state (init_state N) = ([], N + simple_clss_theory N , {#}, None)\<close>
  by (auto simp: abs_state_def conflicting_clss_def theory_entailed_clauses_def)

lemma all_struct_inv_init:
  assumes \<open>distinct_mset_mset N\<close>
  shows \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state (init_state N))\<close>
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

lemma bnb_stgy_inv_init: \<open>cdcl_bnb_stgy_inv (init_state N)\<close>
  unfolding cdcl_bnb_stgy_inv_def conflict_is_false_with_level_def by auto

lemma learned_clauses_entailed_init: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state (init_state N))\<close>
  by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init_def)

lemma partial_model_satisfiable\<^sub>\<T>:
  assumes sat: \<open>trail T \<Turnstile>asm N\<close> and
        check: \<open>lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P\<close> and
         cons: \<open>consistent_interp (lits_of_l (trail T))\<close> and
        atms: \<open>atm_of ` lits_of_l (trail T) \<subseteq> atms_of_mm N\<close>
      shows \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
proof -
  obtain J where check: \<open>J \<Turnstile>\<^sub>\<T> P\<close>
   and extends: \<open>lits_of_l (trail T) \<subseteq> J\<close>
   and total: \<open>atm_of ` J = atms_of_mm N\<close>
   and consistent: \<open>consistent_interp J\<close>
     using theory_extendable[OF cons atms check] by auto
  then show ?thesis unfolding satisfiable\<^sub>\<T>_def
    using sat by (meson true_annots_true_cls true_clss_mono_left)
qed

lemma rtranclp_bnb_init_clss:
  assumes run: \<open>cdcl_bnb\<^sup>*\<^sup>* (init_state N) T\<close>
  shows \<open>init_clss T = N\<close>
using rtranclp_cdcl_bnb_no_more_init_clss[OF run] by auto

lemma full_bnb_stgy_init_clss:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close>
          shows \<open>init_clss T = N\<close>
proof -
  have run: \<open>cdcl_bnb\<^sup>*\<^sup>* (init_state N) T\<close>
    using full unfolding full_def by (simp add: rtranclp_cdcl_bnb_stgy_cdcl_bnb) 
  then show ?thesis
    using rtranclp_bnb_init_clss[OF run] by auto
qed

lemma full_bnb_stgy_invs:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and
          distinct: \<open>distinct_mset_mset N\<close>
        shows \<open>no_strange_atm T\<close>
              \<open>consistent_interp (lits_of_l (trail T))\<close>
proof -
  have run: \<open>cdcl_bnb\<^sup>*\<^sup>* (init_state N) T\<close>
    using full unfolding full_def by (simp add: rtranclp_cdcl_bnb_stgy_cdcl_bnb) 
  have init_T: \<open>init_clss T = N\<close> 
    using full_bnb_stgy_init_clss[OF full] by auto
  then have T_inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state T)\<close>
    using run rtranclp_cdcl_bnb_stgy_all_struct_inv distinct all_struct_inv_init by auto 
  then show \<open>no_strange_atm T\<close>
    unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def no_strange_atm_no_strange_atm by simp
  show \<open>consistent_interp (lits_of_l (trail T))\<close>
    using T_inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def 
      cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def by auto
qed

lemma full_bnb_stgy_atms_subset:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and
          distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>atm_of ` lits_of_l (trail T) \<subseteq> atms_of_mm N\<close>
proof -
  have \<open>no_strange_atm T\<close>
    using full_bnb_stgy_invs(1)[OF full distinct] by auto
  then show ?thesis 
    unfolding no_strange_atm_def full_bnb_stgy_init_clss[OF full] by auto
qed

theorem cdcl\<^sub>\<T>_final_state:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and 
          distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory N))) \<or> 
          (conflicting T = None \<and> trail T \<Turnstile>asm N + simple_clss_theory N \<and> consistent_interp (lits_of_l (trail T)))\<close>
  using full_cdcl_bnb_final_state_conclusive[OF full all_struct_inv_init bnb_stgy_inv_init learned_clauses_entailed_init]
  conflicting_clss_def distinct init_state_clss theory_entailed_clauses_def by auto 

theorem cdcl\<^sub>\<T>_sound:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(conflicting T = Some {#} \<and> unsatisfiable\<^sub>\<T> (set_mset N)) \<or>
         (conflicting T = None \<and> trail T \<Turnstile>asm N \<and> lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P \<and>
          satisfiable\<^sub>\<T> (set_mset N))\<close> (is \<open>?A \<or> ?B\<close>)
proof -
  have H: \<open>(conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory N))) \<or> 
          (conflicting T = None \<and> trail T \<Turnstile>asm N + simple_clss_theory N \<and> consistent_interp (lits_of_l (trail T)))\<close> (is \<open>?C \<or> ?D\<close>)
    by (rule cdcl\<^sub>\<T>_final_state[OF full distinct])
  then have atms: \<open>atm_of ` lits_of_l (trail T) \<subseteq> atms_of_mm N\<close>
     using full_bnb_stgy_atms_subset[OF full distinct] by auto
  have \<open>?A\<close> if I1: \<open>?C\<close>
    using unsat_with_lemmas_not_satisfiable\<^sub>\<T>[of N] I1 by auto
  moreover have \<open>?B\<close> if I2: \<open>?D\<close>
  proof -
    have asm: \<open>(trail T) \<Turnstile>asm N\<close>
      using that by auto 
    then have cons: \<open>consistent_interp (lits_of_l (trail T))\<close> and 
               sat: \<open>(lits_of_l (trail T)) \<Turnstile>sm N\<close>
      using that apply auto[1]
      using asm true_annots_true_cls by blast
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
          using consistent_CNot_not[OF cons] conflict
          by (auto simp: true_annots_true_cls)
    qed
    have saT: \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
      using partial_model_satisfiable\<^sub>\<T> asm atms check cons by blast 
    then show ?thesis 
      using I2 asm check saT by blast
  qed
  ultimately show ?thesis
    using H by auto
qed

corollary
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>((trail T) \<Turnstile>asm N \<and> lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P) \<longleftrightarrow> satisfiable\<^sub>\<T> (set_mset N)\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
proof 
  assume A1: \<open>?A\<close>
  have atms: \<open>atm_of ` lits_of_l (trail T) \<subseteq> atms_of_mm N\<close>
    using full_bnb_stgy_atms_subset[OF full distinct] by auto
  have cons: \<open>consistent_interp (lits_of_l (trail T))\<close>
    using full_bnb_stgy_invs(2)[OF full distinct] by auto
  then show \<open>?B\<close>
    using partial_model_satisfiable\<^sub>\<T> using A1 atms by blast 
next
  assume B1: \<open>?B\<close>
  then show A2: \<open>?A\<close>
    using cdcl\<^sub>\<T>_sound[OF full distinct] by auto
qed

(*TODO: Termination*)
fun cdcl\<^sub>\<T>_measure where
\<open>cdcl\<^sub>\<T>_measure S =
  [(3::nat) ^ (card (atms_of_mm (init_clss S))) - card (set_mset (learned_clss S)),
    if conflicting S = None then 1 else 0,
    if conflicting S = None then card (atms_of_mm (init_clss S)) - length (trail S)
    else length (trail S)
    ]\<close>


(*Still confusing me: One is the locales own version, one is the "parents" version, they are not the same (for obvious reasons)*)
thm cdcl\<^sub>W_stgy_step_decreasing 
thm cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_stgy_step_decreasing
thm cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure_decreasing

(*
lemma cdcl\<^sub>W_stgy_no_relearned_clause:
  assumes
    cdcl: \<open>backtrack S T\<close> and
    inv: \<open>cdcl\<^sub>W_all_struct_inv S\<close> and
    smaller: \<open>no_smaller_propa S\<close>
  shows
    \<open>mark_of (hd_trail T) \<notin># clauses S\<close>
*)

lemma cdcl\<^sub>\<T>_stgy_no_relearned_clause:
  assumes cdcl: \<open>cdcl\<^sub>W_restart_mset.backtrack (abs_state S) T\<close> and
           inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S)\<close> and
       smaller: \<open>no_smaller_propa S\<close>
     shows \<open>mark_of (cdcl\<^sub>W_restart_mset.hd_trail T) \<notin># CDCL_W_Abstract_State.learned_clss (abs_state S)\<close>
  sorry

find_theorems \<open>[] = CDCL_W_Abstract_State.trail _\<close>

lemma cdcl\<^sub>\<T>_restart_measure_decreasing:
  assumes step\<^sub>W: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W (abs_state S) (abs_state T)\<close> and
            inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S)\<close> and
        smaller: \<open>no_smaller_propa S\<close>
           shows \<open>(cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state T), cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state S)) \<in> lexn less_than 3\<close>
proof -
  have step_restart: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart (abs_state S) (abs_state T)\<close>
    by (simp add: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_cdcl\<^sub>W_restart step\<^sub>W) 
  show \<open>?thesis\<close> proof (intro cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure_decreasing[OF step_restart], goal_cases)
    case 1
    then show ?case sorry
  next
    case 2
    then show ?case
      using cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learnel_clss_mono step\<^sub>W by blast 
  next
    case (3 S')
    then show ?case
      using cdcl\<^sub>\<T>_stgy_no_relearned_clause inv smaller by auto 
  next
    case 4
    then show ?case using inv by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def)
  next
    case 5
    then show ?case using inv by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def)
  next
    case 6
    then show ?case using inv by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def)
  next
    case 7
    then show ?case using inv by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def)
  next
    case 8
    then show ?case using inv by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def)
  qed
qed

find_theorems learned_clss _ \<open>(\<subseteq>#)\<close>

theorem cdcl_bnb_stgy_step_decreasing:
  assumes step: \<open>cdcl_bnb_stgy S T\<close> and
          inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S)\<close> and
      smaller: \<open>no_smaller_propa S\<close>
  shows \<open>(cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state T), cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state S)) \<in> lexn less_than 3\<close>
  using assms proof (cases rule: cdcl_bnb_stgy.cases)
  case cdcl_bnb_conflict
  then show ?thesis 
    by (elim conflictE; simp add: lexn3_conv)
next
  case cdcl_bnb_propagate
  then have step\<^sub>W: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W (abs_state S) (abs_state T)\<close>
    by (simp add: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W.simps cdcl_bnb_propagate propagate_propagate) 
  show ?thesis 
    by (rule cdcl\<^sub>\<T>_restart_measure_decreasing[OF step\<^sub>W inv smaller])
next
  case cdcl_bnb_conflict_opt
  then show ?thesis
    by (elim conflict_optE; simp add: lexn3_conv)
next
  case cdcl_bnb_other'
    then have step\<^sub>W: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W (abs_state S) (abs_state T)\<close>
      by (simp add: cdcl\<^sub>W_o_cdcl\<^sub>W_o cdcl\<^sub>W_restart_mset.W_other)  
    show ?thesis 
      by (rule cdcl\<^sub>\<T>_restart_measure_decreasing[OF step\<^sub>W inv smaller])
qed

end

end