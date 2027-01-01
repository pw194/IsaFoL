theory CDCL_T
  imports Theory_Intf CDCL_W_Bound
begin

section \<open>Abstract CDCL(\<T>)\<close>
text 
\<open>
  This file offers a simple formalization of an abstract CDCL(\<T>) calculus. We use the existing
  \<^file>\<open>CDCL_W_Bound.thy\<close> development which offers an abstraction of the simulation idea as performed
  with DPLL, but on CDCL calculi. For this we swap to the more complex locale definitions of CDCL.
\<close>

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
  theory_context theory_entails_clauses theory_consistency P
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
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_consistency :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and 
    P :: \<open>'p\<close>
begin

subsection \<open>Sublocale proofs\<close>
text 
\<open>
  The locales of \<^file>\<open>CDCL_W_Bound.thy\<close> express an abstract CDCL calculus that allows to use clauses
  that are entailed by some external reason (in our case, the theory) and also lazily identify
  these conflicts. The function \<open>\<lambda>N _. simple_clss_theory N\<close> provides the computation of the set
  of extra clauses. Here, these clauses are simply our theory lemmas. Moreover, the set is static,
  where the interface of the calculus would allow us to change it depending on some weight, which
  I omitted.
\<close>
definition theory_entailed_clauses :: \<open>'v clauses \<Rightarrow> unit \<Rightarrow> 'v clauses\<close> where
  \<open>theory_entailed_clauses N _ = simple_clss_theory_mod_N N\<close>

text \<open>I added this definition due to simplifier loops. Isabelle will not unfold it on its own.\<close>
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

lemma atms_of_conflicting_clss\<^sub>\<T>: \<open>atms_of_mm (conflicting_clss S) \<subseteq> atms_of_mm (init_clss S)\<close> 
  unfolding conflicting_clss_def theory_entailed_clauses_def
  by (simp add: atms_of_mm_simple_clss_theory_mod_N_subset)

lemma distinct_mset_mset_conflicting_clss\<^sub>\<T>: \<open>distinct_mset_mset (conflicting_clss S)\<close>
  unfolding conflicting_clss_def theory_entailed_clauses_def
  by (simp add: simple_clss_theory_mod_N_distinct_mset_mset)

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
  apply (auto simp: atms_of_conflicting_clss\<^sub>\<T> distinct_mset_mset_conflicting_clss\<^sub>\<T>)
  unfolding additional_info_def additional_info'_def
  by (auto split: prod.splits)

subsection \<open>Invariants\<close>
text 
\<open>
  Different to DPLL(\<T>) where we had \<open>dpll\<^sub>w_all_inv\<close> as our only invariants, in CDCL we can express
  many different additional invariants. The following are three of them that I required to state
  the subsequent lemmas and theorems that come after it.

\<^term>\<open>cdcl\<^sub>W_all_struct_inv\<close> defined on \<^term>\<open>abs_state\<close>\<open>
  \<triangleright> no_strange_atm S:    
    All atoms are in the set of clauses
  
  \<triangleright> cdcl\<^sub>W_M_level_inv S: 
    The trail is consistent and contains no duplicates
  
  \<triangleright> (\<forall>s \<in># learned_clss S. \<not>tautology s):
    We did not learn a tautology

  \<triangleright> distinct_cdcl\<^sub>W_state S:
    There is no duplicate literal within any clause / the formula (or anywhere else)
  
  \<triangleright> cdcl\<^sub>W_conflicting S:
    The conflict is a clause falsified by the trail and every reason clause is unit 
    wrt. the trail older than the literal
  
  \<triangleright> all_decomposition_implies_m (clauses S) (get_all_ann_decomposition (trail S)):
    Every non-decision literal in M is a logical consequence of the previous decisions and N+U
  
  \<triangleright> cdcl\<^sub>W_learned_clause S:
    A conflicting clause is entailed by our clauses and all reasons are part of our clauses
\<close>

\<^term>\<open>cdcl_bnb_stgy_inv\<close> defined on the abstract state \<^typ>\<open>'st\<close>
\<open>
  \<triangleright> conflict_is_false_with_level S:
    At least one literal of the current level is involved in the conflict

  \<triangleright> no_smaller_confl S
    No conflict with below some decision (conflicts as early as possible)
\<close>

\<^term>\<open>cdcl\<^sub>W_learned_clauses_entailed_by_init\<close> defined on the abstract state \<^typ>\<open>'st\<close>
\<open>
  \<triangleright> init_clss S \<Turnstile>psm learned_clss S
    The learned clause is always entailed by the initial clause set, 
    which in our case contains the lemmas
\<close>
\<close>

lemma abs_state_helper: \<open>abs_state (init_state N) = ([], N + simple_clss_theory_mod_N N , {#}, None)\<close>
  by (auto simp: abs_state_def conflicting_clss_def theory_entailed_clauses_def)

lemma all_struct_inv_init:
  assumes \<open>distinct_mset_mset N\<close>
  shows \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state (init_state N))\<close>
  unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def abs_state_helper
  apply auto
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.no_strange_atm_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.no_strange_atm_def cdcl\<^sub>W_restart_mset_state)
  subgoal using assms simple_clss_theory_mod_N_distinct_mset_mset by (auto simp: cdcl\<^sub>W_restart_mset.distinct_cdcl\<^sub>W_state_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_conflicting_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clause_def cdcl\<^sub>W_restart_mset_state)
  subgoal by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clause_def cdcl\<^sub>W_restart_mset.reasons_in_clauses_def cdcl\<^sub>W_restart_mset_state)
  done

lemma bnb_stgy_inv_init: \<open>cdcl_bnb_stgy_inv (init_state N)\<close>
  unfolding cdcl_bnb_stgy_inv_def conflict_is_false_with_level_def by auto

lemma learned_clauses_entailed_init: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init (abs_state (init_state N))\<close>
  by (auto simp: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init_def)

subsection \<open>The CDCL(\<T>) rules\<close>
text 
\<open>
  The two main predicates of interest are as follows:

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

  The first does not define any strategy, so rule applications can be performed in any order.
  The second one does define a strategy. We are preferring conflicts and propagations equally over
  decisions and the conflict analysis rules. Do note that a theory conflict is not restricting the
  calculus to perform decisions! We can identify them lazily, at any point (if the conflict slot is
  empty). This means however, that we might find conflicts that only contain "old" literals from
  previous decision levels. For this reason we cut back the trail for now, in order to restore the
  invariants and perform conflict analysis as usual. As a last remark, every strategy step is 
  obviously a non strategy step, which is also used below.
\<close>


subsection \<open>Helper lemmas\<close>
text 
\<open>
  These lemmas were created while working on the soundness proofs that come after this section.
  They are better understood in the context of the major proofs than individually.
\<close>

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

subsection \<open>Soundness\<close>
text
\<open>
  The goal was to reuse the already existing theorem in \<^file>\<open>CDCL_W_Bound.thy\<close>:
  \<open>full_cdcl_bnb_final_state_conclusive\<close> already gives us everything we want. The goal was merely
  to show its premises, that is:
    \<triangleright> The \<^term>\<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv\<close> invariant holds for the extended initial 
      state. Note that the extension for CDCL is called \<^term>\<open>abs_state\<close>
    \<triangleright> The \<^term>\<open>cdcl_bnb_stgy_inv\<close> invariant holds for the plain initial state
    \<triangleright> The \<^term>\<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_learned_clauses_entailed_by_init\<close> assumption holds for the
      extended initial state
  All of these lemmas are found in the previous subsections. Further we need the distinct assumption
  because the CDCL invariants break for arbitrary clauses. We need every clause to have no
  duplicate literals to satisfy and preserve the invariants.
\<close>
theorem cdcl\<^sub>\<T>_final_state:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and 
          distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory_mod_N N))) \<or> 
          (conflicting T = None \<and> trail T \<Turnstile>asm N + simple_clss_theory_mod_N N \<and> consistent_interp (lits_of_l (trail T)))\<close>
  using full_cdcl_bnb_final_state_conclusive[OF full all_struct_inv_init bnb_stgy_inv_init learned_clauses_entailed_init]
  conflicting_clss_def distinct init_state_clss theory_entailed_clauses_def by auto

theorem cdcl\<^sub>\<T>_sound:
  assumes full: \<open>full cdcl_bnb_stgy (init_state N) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(conflicting T = Some {#} \<and> unsatisfiable\<^sub>\<T> (set_mset N)) \<or>
         (conflicting T = None \<and> trail T \<Turnstile>asm N \<and> lits_of_l (trail T) \<Turnstile>\<^sub>\<T> P \<and>
          satisfiable\<^sub>\<T> (set_mset N))\<close> (is \<open>?A \<or> ?B\<close>)
proof -
  have H: \<open>(conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory_mod_N N))) \<or> 
          (conflicting T = None \<and> trail T \<Turnstile>asm N + simple_clss_theory_mod_N N \<and> consistent_interp (lits_of_l (trail T)))\<close> (is \<open>?C \<or> ?D\<close>)
    by (rule cdcl\<^sub>\<T>_final_state[OF full distinct])
  then have atms: \<open>atm_of ` lits_of_l (trail T) \<subseteq> atms_of_mm N\<close>
     using full_bnb_stgy_atms_subset[OF full distinct] by auto
  have \<open>?A\<close> if I1: \<open>?C\<close>
    using theory_lemmas_sat_iff_mod_N_sat unsatisfiable_with_lemmas_unsatisfiable\<^sub>\<T>[of N] I1 by auto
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
      then obtain C where conflict: \<open>trail T \<Turnstile>as CNot C\<close> and 
                               ent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}\<close> and 
                            simple: \<open>C \<in> simple_clss (atm_of ` lits_of_l (trail T))\<close>
        using theory_conflict_trail I2 by blast 
      have \<open>C \<in># simple_clss_theory_mod_N N\<close>
        unfolding simple_clss_theory_mod_N_def 
        using simple_clss_mono[OF atms]
         ent simple simple_clss_theory_mod_N_finite
         set_mset_simple_clss_theory by auto  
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

text \<open>Showing the same shape as for DPLL(\<T>)\<close>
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

subsection \<open>Termination\<close>
text 
\<open>
  There was not yet any termination proof to be found in \<^file>\<open>CDCL_W_Bound.thy\<close>. The main idea is to
  re-use an existing measure: \<^term>\<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure\<close> which is defined as
  follows (more precisely we consider a lexicographic order on lists of length exactly three):

    \<open>fun cdcl\<^sub>W_restart_measure where
       cdcl\<^sub>W_restart_measure S =
        [(3::nat) ^ (card (atms_of_mm (init_clss S))) - card (set_mset (learned_clss S)),
          if conflicting S = None then 1 else 0,
          if conflicting S = None then card (atms_of_mm (init_clss S)) - length (trail S)
          else length (trail S)
        ]\<close>

  The proof proceeds by showing that any CDCL(\<T>) strategy step decreases the measure. That is:
    1. If we have a conflict step, then it follows immediately by computation
    2. If we have a theory conflict step, then it follows immediately by computation
    3. If we have any of the following steps: propagate, decide, skip, resolve, backtrack,
          we can show that we have a simulation step on the extended state and conclude via 
          the lemma \<open>cdcl\<^sub>\<T>_restart_measure_decreasing\<close>. I use this lemma over 
          the \<open>cdcl\<^sub>W_stgy_step_decreasing\<close> lemma as, while the latter requires less premises to
          be shown, it does require our step to be a \<^term>\<open>cdcl\<^sub>W_stgy\<close> step. However, a 
          \<^term>\<open>cdcl_bnb_stgy\<close> step does not give us that in general! Moreover, we require 
          \<^term>\<open>no_smaller_propa\<close> on the plain and not the extended state, as the invariant does not
          necessarily hold on a state extension! To use the latter lemma, I also had to prove that
          we do not re-learn any clause from both our clauses \<open>N\<close> as well as our theory lemmas.
\<close>
lemma cdcl\<^sub>\<T>_stgy_no_relearned_clause:
  assumes cdcl: \<open>cdcl\<^sub>W_restart_mset.backtrack (abs_state S) T\<close> and
           inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S)\<close> and
       smaller: \<open>no_smaller_propa S\<close>
     shows \<open>mark_of (cdcl\<^sub>W_restart_mset.hd_trail T) \<notin># CDCL_W_Abstract_State.learned_clss (abs_state S)\<close>
proof (rule ccontr)
  assume n_dist: \<open>\<not> ?thesis\<close>
  obtain L D K M1 M2 D' i where
      confl_S: \<open>CDCL_W_Abstract_State.conflicting (abs_state S) = Some (add_mset L D)\<close> and
      decomp: \<open>(Decided K # M1, M2) \<in> set (get_all_ann_decomposition (CDCL_W_Abstract_State.trail (abs_state S)))\<close> and
      lev_L: \<open>get_maximum_level (CDCL_W_Abstract_State.trail (abs_state S)) (add_mset L D') = CDCL_W_Abstract_State.backtrack_lvl (abs_state S)\<close> and
      max_D_L: \<open>get_level (CDCL_W_Abstract_State.trail (abs_state S)) L = CDCL_W_Abstract_State.backtrack_lvl (abs_state S)\<close> and 
      i: \<open>get_maximum_level (CDCL_W_Abstract_State.trail (abs_state S)) D' \<equiv> i\<close> and
      lev_K: \<open>get_level (CDCL_W_Abstract_State.trail (abs_state S)) K = Suc i\<close> and
      D_D': \<open>D' \<subseteq># D\<close> and
      \<open>cdcl\<^sub>W_restart_mset.clauses (abs_state S) \<Turnstile>pm add_mset L D'\<close> and
      T: \<open>T \<sim>m CDCL_W_Abstract_State.cons_trail (Propagated L (add_mset L D')) (cdcl\<^sub>W_restart_mset.reduce_trail_to M1 
          (CDCL_W_Abstract_State.add_learned_cls (add_mset L D') (CDCL_W_Abstract_State.update_conflicting None (abs_state S))))\<close>
    using cdcl by (elim cdcl\<^sub>W_restart_mset.backtrackE)
  obtain M2' where M2': \<open>trail S = (M2' @ M2) @ Decided K # M1\<close>
    using decomp by auto
  have inv_T: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv T\<close> 
      using cdcl inv   
      by (meson cdcl\<^sub>W_restart_mset.backtrack cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_bj_cdcl\<^sub>W_stgy cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_stgy_cdcl\<^sub>W_all_struct_inv) 
  have M1_D': \<open>M1 \<Turnstile>as CNot D'\<close>
    using cdcl\<^sub>W_restart_mset.backtrack_M1_CNot_D'[of \<open>abs_state S\<close> D' \<open>i\<close> K M1 M2 L \<open>add_mset L D\<close> T
        \<open>Propagated L (add_mset L D')\<close>] inv confl_S decomp i T D_D' lev_K lev_L max_D_L
    unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_conflicting_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def
    by (auto simp: subset_mset_trans_add_mset)
  have \<open>undefined_lit M1 L\<close>
    using inv_T T decomp unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def
    by (auto simp: defined_lit_map) 
  moreover have \<open>D' + {#L#} \<in># clauses S\<close>
    using n_dist T by (auto simp: clauses_def)
  ultimately show \<open>False\<close> 
    using smaller M1_D' unfolding no_smaller_propa_def M2' by blast
qed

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
    then show ?case using step\<^sub>W
    proof (cases)
      case W_propagate
      then show ?thesis
        by (elim cdcl\<^sub>W_restart_mset.propagateE; simp add: cdcl\<^sub>W_restart_mset_state_eq_eq) 
    next
      case W_conflict
      then show ?thesis by (elim cdcl\<^sub>W_restart_mset.conflictE; simp add: cdcl\<^sub>W_restart_mset_state_eq_eq)
    next
      case W_other
      then show ?thesis
        by (cases rule: cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_o_rule_cases;
            elim cdcl\<^sub>W_restart_mset.rulesE;
            auto simp: cons_trail_state_eq cdcl\<^sub>W_restart_mset_state_eq_eq cdcl\<^sub>W_restart_mset_state)
    qed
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

lemma wf_cdcl\<^sub>\<T>:
  \<open>wf {(T, S). cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S) \<and> no_smaller_propa S \<and> cdcl_bnb_stgy S T}\<close>
proof -
  have \<open>wf {(T, S). (cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state T), cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state S)) \<in> lexn less_than 3}\<close>
    by (simp add: wf_lexn wf_if_measure_f) 
  then show ?thesis 
  proof (rule wf_subset)
    show \<open>{(T, S). cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S) \<and> no_smaller_propa S \<and> cdcl_bnb_stgy S T}
    \<subseteq> {(T, S). (cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state T), cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_restart_measure (abs_state S)) \<in> lexn less_than 3}\<close> (is \<open>?A \<subseteq> ?B\<close>)
    proof
      fix x
      assume \<open>x \<in> ?A\<close>
      then show \<open>x \<in> ?B\<close>
        using cdcl_bnb_stgy_step_decreasing by force
    qed
  qed
qed

subsection \<open>No smaller propagations invariant\<close>
text 
\<open>
  The main invariant I used for termination included \<^term>\<open>no_smaller_propa\<close>. Preservation for the
  structural invariants were already provided by the existing developments. However, only a subset
  of the necessary proofs to show that \<^term>\<open>no_smaller_propa\<close> is preserved by a \<^term>\<open>cdcl_bnb_stgy\<close>
  step (for example, \<open>ocdcl\<^sub>W_no_smaller_propa\<close>). Here I show that indeed, the property remains
  preserved for any step of our strategy. This will be important later on for the implementation.
\<close>
lemma no_smaller_propa_update_conflicting: \<open>no_smaller_propa S 
    \<Longrightarrow> no_smaller_propa (update_conflicting (Some C) (reduce_trail_wrt_clause C S))\<close>
      using clauses_update_conflicting no_smaller_propa_def reduce_trail_wrt_clause_simps(4) 
        trail_reduce_trail_wrt_clause_decomp trail_update_conflicting by metis

lemma cdcl_bnb_stgy_no_smaller_propa:
  assumes step: \<open>cdcl_bnb_stgy S T\<close> and
       smaller: \<open>no_smaller_propa S\<close> and
           inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state S)\<close>
        shows \<open>no_smaller_propa T\<close>
  using assms(1) proof (cases rule: cdcl_bnb_stgy.cases)
  case cdcl_bnb_conflict
  then show ?thesis
    using smaller by (auto simp: no_smaller_propa_def elim!: rulesE)
next
  case cdcl_bnb_propagate
  then show ?thesis using assms(2) 
      by (auto simp: no_smaller_propa_def propagated_cons_eq_append_decide_cons elim!: rulesE)
next
  case cdcl_bnb_conflict_opt
  then show ?thesis
    using smaller no_smaller_propa_reduce_trail_to no_smaller_propa_update_conflicting 
    by (auto simp: no_smaller_propa_def elim!: conflict_optE; blast) 
next
  case cdcl_bnb_other'
  then show ?thesis using assms ocdcl\<^sub>W_no_smaller_propa by auto
qed

end

end