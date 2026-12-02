theory CDCL_T_Old
imports CDCL.CDCL_W CDCL_W_Bound CDCL.CDCL_W_Implementation
begin
section \<open>CDCL(\<T>)\<close>
text 
\<open>
  This file offers a simple, experimental formalization of an abstract CDCL(\<T>) calculus.
  Note that instead of writing the calculus from sratch, we use already existing machinery
  inside  \<^file>\<open>CDCL_W_Bound.thy\<close>. Further, I try to lift my ideas of my DPLL(\<T>) formalization to
  CDCL.
\<close>

subsection \<open>The theory problem locale\<close>
text 
\<open>
  The locale stays the same with one exception. The treatment of the theory, that is our \<open>P\<close>,
  can not be a free variable as in DPLL(\<T>). In hindsight, fixing it from the start might have been 
  a good idea. There are two initial ways to handle the \<open>P\<close> that I see, one of which is fixing it 
  inside the locale. The other idea is discussed later in this file.
\<close>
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

subsection \<open>Theory lemmas\<close>
text \<open>As before, we define the theory lemmas as an additional clause set\<close>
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

subsection \<open>State extension\<close>
text
\<open>
  The definition \<open>state\<^sub>\<T>\<close> below us different than from the development of DPLL(\<T>). Here,
  \<open>state\<^sub>\<T>\<close> stands for the 

    state :: \<open>'st \<Rightarrow> ('v, 'v clause) ann_lits \<times> 'v clauses \<times> 
                'v clauses \<times> 'v clause option \<times> 'a \<times> 'b\<close>   

  function which, given some abstract state S, should map S to the state

    (M, N, U, D, W, ...) where 
      \<triangleright> M is our trail
      \<triangleright> N are the initial clauses
      \<triangleright> U are the learned clauses
      \<triangleright> D is the conflict position
      \<triangleright> W is a weight and
      \<triangleright> ... indicates additional information that we can encode

  Since I couldn't think of any additional information, I chose unit () for it. 
  The choice of weight is more interesting, as we could theoretically plug in our \<open>P\<close>
  here. Since \<open>P\<close> is computed from an input formula \<open>F\<close> however, and does not add anything to the
  later implementation in code, but merely for the proofs, I decided to not include it and also
  choose unit for the weight.

  Moreover, initially I chose (\<lambda>S. ()) but added the definition \<open>weight\<^sub>\<T>\<close> because the former caused
  simp loops due to conflicting_clss lemmas that are declared as simp.
\<close>
definition state\<^sub>\<T> where
\<open>state\<^sub>\<T> S = (raw_trail S, raw_init_clss S, raw_learned_clss S, raw_conflicting S, (), ())\<close>

definition weight\<^sub>\<T> :: \<open>'v cdcl\<^sub>W_restart_state \<Rightarrow> unit\<close> where
  \<open>weight\<^sub>\<T> S = ()\<close>

text 
\<open>
  The locales of \<^file>\<open>CDCL_W_Bound.thy\<close> express an abstract CDCL calculus that allows to use clauses
  that are entailed by some external reason (in our case, the theory) and also lazily identify
  these conflicts. The function \<open>\<lambda>N _. simple_clss_theory N\<close> provides the computation of the set
  of extra clauses. Here, these clauses are simply our theory lemmas. Moreover, the set is static,
  where the interface of the calculus would allow us to change it depending on some weight, which
  I omitted.
\<close>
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


subsection \<open>Satisfiability\<close>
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

subsection \<open>Invariants\<close>
text 
\<open>
  Different to DPLL(\<T>) where we had \<open>dpll\<^sub>w_all_inv\<close> as our only invariant, in CDCL we can express
  many different additional invariants. The following are three of them that I required to state
  the subsequent lemmas and theoresm that come after it.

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
    Every non-decision literal in M is a logical consequence of the previous decisions and N
  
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
  calculus to perform decisions! We can identify them lazily, instead of doing it eagerly.

  As a last remark, every strategy step is obviously a non strategy step, which is also used below.
\<close>

subsection \<open>Soundness\<close>

thm full_cdcl_bnb_final_state_conclusive
thm conflict_opt.simps
thm abs_state_def

lemma partial_model_satisfiable\<^sub>\<T>:
  assumes sat: \<open>raw_trail T \<Turnstile>asm N\<close> and
        check: \<open>lits_of_l (raw_trail T) \<Turnstile>\<^sub>\<T> P\<close> and
         cons: \<open>consistent_interp (lits_of_l (raw_trail T))\<close> and
        atms: \<open>atm_of ` lits_of_l (raw_trail T) \<subseteq> atms_of_mm N\<close>
      shows \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
proof -
  obtain J where check: \<open>J \<Turnstile>\<^sub>\<T> P\<close>
   and extends: \<open>lits_of_l (raw_trail T) \<subseteq> J\<close>
   and total: \<open>atm_of ` J = atms_of_mm N\<close>
   and consistent: \<open>consistent_interp J\<close>
     using theory_extendable[OF cons atms check] by auto
  then show ?thesis unfolding satisfiable\<^sub>\<T>_def
    using sat by (meson true_annots_true_cls true_clss_mono_left)
qed

lemma full_bnb_stgy_init_clss:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and
          distinct: \<open>distinct_mset_mset N\<close>
        shows \<open>raw_init_clss T = N\<close>
proof -
  have run: \<open>cdcl_bnb\<^sup>*\<^sup>* ([], N, {#}, None) T\<close>
    using full unfolding full_def by (simp add: rtranclp_cdcl_bnb_stgy_cdcl_bnb) 
  then show ?thesis
    using rtranclp_cdcl_bnb_no_more_init_clss[OF run] by auto
qed

lemma full_bnb_stgy_invs:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and
          distinct: \<open>distinct_mset_mset N\<close>
        shows \<open>no_strange_atm T\<close>
              \<open>consistent_interp (lits_of_l (raw_trail T))\<close>
proof -
  have run: \<open>cdcl_bnb\<^sup>*\<^sup>* ([], N, {#}, None) T\<close>
    using full unfolding full_def by (simp add: rtranclp_cdcl_bnb_stgy_cdcl_bnb) 
  have init_T: \<open>raw_init_clss T = N\<close> 
    using full_bnb_stgy_init_clss[OF full distinct] by auto
  then have T_inv: \<open>cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv (abs_state T)\<close>
    using run rtranclp_cdcl_bnb_stgy_all_struct_inv all_struct_inv_init distinct by blast
  then show \<open>no_strange_atm T\<close>
    unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def no_strange_atm_no_strange_atm by simp
  show \<open>consistent_interp (lits_of_l (raw_trail T))\<close>
    using T_inv unfolding cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_all_struct_inv_def 
      cdcl\<^sub>W_restart_mset.cdcl\<^sub>W_M_level_inv_def by auto
qed

lemma full_bnb_stgy_atms_subset:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and
          distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>atm_of ` lits_of_l (raw_trail T) \<subseteq> atms_of_mm N\<close>
proof -
  have \<open>no_strange_atm T\<close>
    using full_bnb_stgy_invs(1)[OF full distinct] by auto
  then show ?thesis 
    unfolding no_strange_atm_def full_bnb_stgy_init_clss[OF full distinct] by auto
qed

theorem cdcl\<^sub>\<T>_final_state:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and 
          distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(raw_conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory N))) \<or> 
          (raw_conflicting T = None \<and> raw_trail T \<Turnstile>asm N + simple_clss_theory N \<and> consistent_interp (lits_of_l (raw_trail T)))\<close>
  using full_cdcl_bnb_final_state_conclusive[OF full all_struct_inv_init bnb_stgy_inv_init learned_clauses_entailed_init]
  using conflicting_clss_def distinct init_state_clss by (metis (mono_tags, lifting) conflicting.simps state_conv trail.simps) 
  
theorem cdcl\<^sub>\<T>_sound:
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>(raw_conflicting T = Some {#} \<and> unsatisfiable\<^sub>\<T> (set_mset N)) \<or>
         (raw_conflicting T = None \<and> raw_trail T \<Turnstile>asm N \<and> lits_of_l (raw_trail T) \<Turnstile>\<^sub>\<T> P \<and>
          satisfiable\<^sub>\<T> (set_mset N))\<close> (is \<open>?A \<or> ?B\<close>)
proof -
  have H: \<open>(raw_conflicting T = Some {#} \<and> unsatisfiable (set_mset (N + simple_clss_theory N))) \<or> 
          (raw_conflicting T = None \<and> raw_trail T \<Turnstile>asm N + simple_clss_theory N \<and> consistent_interp (lits_of_l (raw_trail T)))\<close> (is \<open>?C \<or> ?D\<close>)
    by (rule cdcl\<^sub>\<T>_final_state[OF full distinct])
  then have atms: \<open>atm_of ` lits_of_l (raw_trail T) \<subseteq> atms_of_mm N\<close>
     using full_bnb_stgy_atms_subset[OF full distinct] by auto
  have \<open>?A\<close> if I1: \<open>?C\<close>
    using unsat_with_lemmas_not_satisfiable\<^sub>\<T>[of N] I1 by auto
  moreover have \<open>?B\<close> if I2: \<open>?D\<close>
  proof -
    have asm: \<open>(raw_trail T) \<Turnstile>asm N\<close>
      using that by auto 
    then have cons: \<open>consistent_interp (lits_of_l (raw_trail T))\<close> and 
               sat: \<open>(lits_of_l (raw_trail T)) \<Turnstile>sm N\<close>
      using that apply auto[1]
      using asm true_annots_true_cls by blast
    have check: \<open>lits_of_l (raw_trail T) \<Turnstile>\<^sub>\<T> P\<close>
    proof (rule ccontr)
      assume incons: \<open>\<not> (lits_of_l (raw_trail T) \<Turnstile>\<^sub>\<T> P )\<close>
      then obtain C where conflict: \<open>raw_trail T \<Turnstile>as CNot C\<close>
      and ent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}\<close>
      and simple: \<open>C \<in> simple_clss (atm_of ` lits_of_l (raw_trail T))\<close>
        using theory_conflict_trail I2 by blast 
      have \<open>C \<in># simple_clss_theory N\<close>
        unfolding simple_clss_theory_def using simple_clss_mono[OF atms]
        using ent simple simple_clss_theory_finite by auto  
      then have \<open>lits_of_l (raw_trail T) \<Turnstile> C\<close>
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

(*Not important, just experimenting to match the shape of my dpll\<^sub>\<T>_sound and perhaps factor out
  some proofs *)
corollary
  assumes full: \<open>full cdcl_bnb_stgy ([], N, {#}, None) T\<close> and 
      distinct: \<open>distinct_mset_mset N\<close>
  shows \<open>((raw_trail T) \<Turnstile>asm N \<and> lits_of_l (raw_trail T) \<Turnstile>\<^sub>\<T> P) \<longleftrightarrow> satisfiable\<^sub>\<T> (set_mset N)\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
proof 
  assume A1: \<open>?A\<close>
  have atms: \<open>atm_of ` lits_of_l (raw_trail T) \<subseteq> atms_of_mm N\<close>
    using full_bnb_stgy_atms_subset[OF full distinct] by auto
  have cons: \<open>consistent_interp (lits_of_l (raw_trail T))\<close>
    using full_bnb_stgy_invs(2)[OF full distinct] by auto
  then show \<open>?B\<close>
    using partial_model_satisfiable\<^sub>\<T> using A1 atms by blast 
next
  assume B1: \<open>?B\<close>
  then show A2: \<open>?A\<close>
    using cdcl\<^sub>\<T>_sound[OF full distinct] by auto
qed

end

end