theory Theory_Intf
  imports Entailment_Definition.Partial_Annotated_Herbrand_Interpretation
begin

section \<open>Auxiliary things (TODO: Maybe move these)\<close>

datatype solver_mode = Cheap | Full
type_synonym 'v solver\<^sub>\<T> = \<open>('v literal list \<Rightarrow> 'v literal list option)\<close>

abbreviation clss_of :: \<open>'v literal list list \<Rightarrow> 'v clauses\<close> where
  \<open>clss_of N \<equiv> mset (map mset N)\<close>

lemma set_lit_of_is_lits_of_l: \<open>set (map lit_of Ms) = lits_of_l Ms\<close> 
  by (simp add: lits_of_def)

section \<open>The theory_context locale\<close>
text 
\<open>
  As my attempt to describe theories, I use a theory_context locale in order to talk about theory 
  entailment and consistency. This locale is very abstract. We use it to describe the extension of 
  our clause set by additional clauses that are entailed by the theory context \<open>P\<close>. Our \<open>P\<close> contains
  all the necessary information of our theory to define the notion of consistency and entailment.

    \<triangleright> theory_entails_clauses formalizes if the theory entails all clauses of \<open>N\<close>
    \<triangleright> theory_consistency formalizes if an assignment \<open>I\<close> is consistent in the theory

  Further, the current three locale assumptions:

    \<triangleright> theory_check_sound: says that an assignment \<open>I\<close> that is \<T>-consistent must propositionally
                          satisfy a theory entailed clause that is fully defined in \<open>I\<close>. It builds
                          the link between consistency and entailment.

    \<triangleright> theory_model_found_or_conflict: says that a \<T>-inconsistency of a finite assignment \<open>I\<close>
      means, that there exists some simple clause which the theory entails, and which is falsified 
      by \<open>I\<close>. Further, the conflict can be explained solely with atoms in \<open>I\<close>.

    \<triangleright> theory_extendable: is an experimental addition to the locale as it was needed for a proof.
                         It allows us to extend a consistent, partial model of the theory, to a 
                         total one that covers exactly the finitely many atoms of N.
\<close>

locale theory_context =
  fixes
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_consistency     :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and
    P :: \<open>'p\<close>

assumes
    theory_model_sound: \<open>I \<Turnstile>\<^sub>\<T> P \<Longrightarrow> P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<Longrightarrow> atms_of C \<subseteq> atm_of ` I \<Longrightarrow> I \<Turnstile> C\<close> and
    theory_model_found_or_conflict: \<open>consistent_interp I \<Longrightarrow> finite I \<Longrightarrow> 
      I \<Turnstile>\<^sub>\<T> P \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#} \<and> C \<in> simple_clss (atm_of ` I))\<close> and
    theory_extendable: \<open>consistent_interp I \<Longrightarrow> atm_of ` I \<subseteq> atms_of_mm N \<Longrightarrow>
      I \<Turnstile>\<^sub>\<T> P \<Longrightarrow> \<exists>J. J  \<Turnstile>\<^sub>\<T> P \<and>  I \<subseteq> J \<and> atm_of ` J = atms_of_mm N \<and> consistent_interp J\<close>
begin

subsection \<open>Theory Lemmas\<close>
text 
\<open>
  Given a theory context \<open>P\<close> and clause set \<open>N\<close>, we define the extension of \<open>N\<close> with respect to \<open>P\<close>
  to include all simple clauses that can be build over the atoms in \<open>N\<close>, and which are entailed by 
  the theory. We call these clauses theory lemmas. Note that this set is finite, as the set of 
  simple clauses over \<open>N\<close> is finite as well. 
\<close>
definition simple_clss_theory :: \<open>'v clauses \<Rightarrow> 'v clauses\<close> where
  \<open>simple_clss_theory N = mset_set {C \<in> simple_clss (atms_of_mm N). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}}\<close>

lemma simple_clss_theory_finite: \<open>finite ({C \<in> simple_clss (atms_of_mm N). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}})\<close>
  by (simp add: simple_clss_finite)
  
lemma simple_clss_theory_distinct: \<open>distinct_mset (simple_clss_theory N)\<close>
  by (simp add: simple_clss_theory_def)

lemma set_mset_simple_clss_theory:
  \<open>set_mset (simple_clss_theory N) = {C \<in> simple_clss (atms_of_mm N). P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}}\<close>
  by (simp add: simple_clss_finite simple_clss_theory_def simple_clss_theory_distinct)

lemma atms_of_mm_simple_clss_theory_subset:
  \<open>atms_of_mm (simple_clss_theory N) \<subseteq> atms_of_mm N\<close>
  by (auto simp: set_mset_simple_clss_theory simple_clss_def atms_of_ms_def)

lemma simple_clss_theory_distinct_mset_mset: \<open>distinct_mset_mset (simple_clss_theory N)\<close>
  by (simp add: distinct_mset_set_def set_mset_simple_clss_theory simple_clss_def)

text 
\<open>
  For CDCL, I am using an alternative form that contains all the clauses which are entailed by
  the theory together with N. This should in effect allow us to use the negated decisions as
  the learned clause for a theory conflict, which is generally much less memory heavy than the
  entire trail of arithmetic constraints. it is by no means better for the search, but using this
  definition gives us more expressiveness and allows more clauses to work.
\<close>

definition simple_clss_theory_mod_N :: \<open>'v clauses \<Rightarrow> 'v clauses\<close> where
  \<open>simple_clss_theory_mod_N N = mset_set {C \<in> (simple_clss (atms_of_mm N)). (N + simple_clss_theory N) \<Turnstile>pm C}\<close>

lemma simple_clss_theory_mod_N_finite: \<open>finite ({C \<in> (simple_clss (atms_of_mm N)). (N + simple_clss_theory N) \<Turnstile>pm C})\<close>
  by (simp add: simple_clss_finite)
  
lemma simple_clss_theory_mod_N_distinct: \<open>distinct_mset (simple_clss_theory_mod_N N)\<close>
  by (simp add: simple_clss_theory_mod_N_def)

lemma set_mset_simple_clss_theory_mod_N:
  \<open>set_mset (simple_clss_theory_mod_N N) = {C \<in> (simple_clss (atms_of_mm N)). (N + simple_clss_theory N) \<Turnstile>pm C}\<close>
  by (simp add: simple_clss_finite simple_clss_theory_mod_N_def simple_clss_theory_distinct)

lemma atms_of_mm_simple_clss_theory_mod_N_subset:
  \<open>atms_of_mm (simple_clss_theory_mod_N N) \<subseteq> atms_of_mm N\<close>
  by (auto simp: set_mset_simple_clss_theory_mod_N simple_clss_def atms_of_ms_def)

lemma simple_clss_theory_mod_N_distinct_mset_mset: \<open>distinct_mset_mset (simple_clss_theory_mod_N N)\<close>
  by (simp add: distinct_mset_set_def set_mset_simple_clss_theory_mod_N simple_clss_def)

lemma simple_clss_theory_subset_mod_N: \<open>set_mset (simple_clss_theory N) \<subseteq> set_mset (simple_clss_theory_mod_N N)\<close>
  by (auto simp: simple_clss_finite simple_clss_theory_def simple_clss_theory_mod_N_def simple_clss_theory_finite simple_clss_theory_mod_N_finite) 

lemma simple_clss_theory_subset_ms_mod_N: \<open>simple_clss_theory N \<subseteq># simple_clss_theory_mod_N N\<close>
  using distinct_subseteq_iff simple_clss_theory_distinct simple_clss_theory_subset_mod_N by blast

subsection \<open>Consistency and Entailment Lemmas\<close>

lemma theory_conflict_trail:
  assumes cons: \<open>consistent_interp (lits_of_l M)\<close> and conf: \<open>\<not> lits_of_l M \<Turnstile>\<^sub>\<T> P\<close>
  obtains C where \<open>(M \<Turnstile>as CNot C)\<close> \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#})\<close> \<open>(C \<in> simple_clss (atm_of ` lits_of_l M))\<close>
  using assms proof -
  let ?N = \<open>mset (map (\<lambda>L. {#lit_of L#}) M)\<close>
  have atms: \<open>(atm_of ` (lits_of_l M)) = (atms_of_mm ?N)\<close> 
    by auto
  have ent: \<open>lits_of_l M \<Turnstile>sm ?N\<close> 
    by (simp add: true_clss_def lits_of_def)
  obtain D where \<open>(lits_of_l M) \<Turnstile>s CNot D\<close> \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#D#}\<close> \<open>D \<in> simple_clss (atm_of ` (lits_of_l M))\<close>
    using theory_model_found_or_conflict [OF cons _] conf by auto
  then show ?thesis
    using that by (auto simp: true_annots_true_cls)
qed

lemma theory_conflict_assignment:
  assumes cons: \<open>consistent_interp I\<close> and conf: \<open>\<not> I \<Turnstile>\<^sub>\<T> P\<close> and fin: \<open>finite I\<close>
  obtains C where \<open>(I \<Turnstile>s CNot C)\<close> \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#})\<close> \<open>(C \<in> simple_clss (atm_of ` I))\<close>
  using assms proof -
  let ?N = \<open>mset_set ((\<lambda>L. {#L#}) ` I)\<close>
  have atms: \<open>(atm_of ` I) = (atms_of_mm ?N)\<close> 
    using fin by (auto simp: atms_of_ms_def image_image) 
  have ent: \<open>I \<Turnstile>sm ?N\<close>
    by (simp add: fin true_clss_def) 
  obtain D where \<open>I \<Turnstile>s CNot D\<close> \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#D#}\<close> \<open>D \<in> simple_clss (atm_of ` I)\<close>
    using theory_model_found_or_conflict [OF cons fin] conf by auto
  then show ?thesis
    using that by (auto simp: true_annots_true_cls)
qed

lemma theory_conflict_subset:
  assumes cons: \<open>consistent_interp I\<close> and 
           fin: \<open>finite I\<close> and
           sub: \<open>\<eta> \<subseteq> I\<close> and 
        incons: \<open>\<not> (\<eta> \<Turnstile>\<^sub>\<T> P)\<close>
      shows \<open>\<not> (I \<Turnstile>\<^sub>\<T> P)\<close>
proof
  have cons': \<open>consistent_interp \<eta>\<close> 
    using cons consistent_interp_subset sub by auto 
  have fin' : \<open>finite \<eta>\<close> using fin
    using rev_finite_subset sub by auto 
  obtain C where cnot: \<open>(\<eta> \<Turnstile>s CNot C)\<close> and
                 tent: \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#})\<close> and
               simple: \<open>(C \<in> simple_clss (atm_of ` \<eta>))\<close>
    using theory_conflict_assignment[OF cons' incons fin'] by auto
  then have H: \<open>atms_of C \<subseteq> atm_of ` I\<close>
    using subset_trans[of \<open>atms_of C\<close> \<open>atm_of ` \<eta>\<close> \<open>atm_of ` I\<close>] image_mono[of _ _ \<open>atm_of\<close>]  
      simple_clssE[OF simple] sub by blast
  assume A: \<open>I \<Turnstile>\<^sub>\<T> P\<close>
  then show \<open>False\<close>
    using cnot sub theory_model_sound[OF A tent H] cons 
      consistent_CNot_not true_clss_mono_left by blast
qed

subsection \<open>Satisfiability for \<T>\<close>
text 
\<open>
  The definition \<open>satisfiable\<^sub>\<T>\<close> says that there exists an assignment \<open>I\<close> such that
    \<triangleright> It can propositionally satisfy the clauses
    \<triangleright> The assignment is \<T>-consistent
    \<triangleright> The assignment is propositionally consistent (in the sense of having no contradictory lits)
    \<triangleright> The assignment is total over \<open>N\<close> (note that \<^term>\<open>satisfiable\<close> uses \<^term>\<open>total_over_m\<close> which
      actually means that atoms(I) \<supseteq> atoms(N) and not (=))
\<close>

definition satisfiable\<^sub>\<T> :: \<open>'v clause set \<Rightarrow> bool\<close> where
  \<open>satisfiable\<^sub>\<T> N \<longleftrightarrow>
     (\<exists>I. I \<Turnstile>s N \<and> I \<Turnstile>\<^sub>\<T> P \<and> consistent_interp I \<and> (atm_of ` I) = (atms_of_ms N))\<close>

abbreviation unsatisfiable\<^sub>\<T> :: \<open>'v clause set \<Rightarrow> bool\<close> where
  \<open>unsatisfiable\<^sub>\<T> CC \<equiv> \<not> satisfiable\<^sub>\<T> CC\<close>

text 
\<open>
  This lemma is a sanity check in case I adjust the definition of theory satisfiability.
  Theory satisfiability should imply propositional satisfiability (but in general not vice versa)
\<close>
lemma satisfiable\<^sub>\<T>_is_satisfiable: \<open>satisfiable\<^sub>\<T> N \<Longrightarrow> satisfiable N\<close>
  using satisfiable\<^sub>\<T>_def by auto

lemma unsatisfiable_with_lemmas_unsatisfiable\<^sub>\<T>:
  assumes
    A1: \<open>unsatisfiable (set_mset (N + simple_clss_theory N))\<close>
  shows \<open>unsatisfiable\<^sub>\<T> (set_mset N)\<close>
proof
  let ?N' = \<open>set_mset N\<close>
  assume sat: \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
  then obtain I where sat: \<open>I \<Turnstile>s ?N'\<close> and 
                    check: \<open>I \<Turnstile>\<^sub>\<T> P\<close> and 
                     cons: \<open>consistent_interp I\<close> and 
                     atms: \<open>(atm_of ` I) = (atms_of_ms ?N')\<close>
    by (auto simp: satisfiable\<^sub>\<T>_def)
  then obtain C where C: \<open>C \<in> (set_mset (N + simple_clss_theory N))\<close> and 
                   conf: \<open>\<not> (I \<Turnstile> C)\<close> and 
                 mutual: \<open>C \<in># N \<or> C \<in># simple_clss_theory N\<close>
    using assms by (meson satisfiable_carac true_clss_def union_iff) 
  then show \<open>False\<close>
  proof (elim disjE)
    assume \<open>\<not> I \<Turnstile> C\<close> and \<open>C \<in># N\<close>
    then show \<open>False\<close>
      using sat true_clss_def by auto 
  next
    assume cnot: \<open>\<not> I \<Turnstile> C\<close> and simple: \<open>C \<in># simple_clss_theory N\<close>
    then have tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {# C #}\<close>
      using set_mset_simple_clss_theory by auto
    then show \<open>False\<close>
      using cnot theory_model_sound[OF check tent] atms
          set_mset_simple_clss_theory simple simple_clssE by fastforce 
  qed
qed

text \<open>This is the contraposition of the previous lemma written down explicitly\<close>
lemma satisfiable\<^sub>\<T>_is_satisfiable_with_lemmas: 
  assumes \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
  shows \<open>satisfiable (set_mset (N + simple_clss_theory N))\<close>
    using assms unsatisfiable_with_lemmas_unsatisfiable\<^sub>\<T> by auto

text \<open>This bridge made some lemmas in CDCL_T easier and prevents duplicated proofs\<close>

lemma theory_lemmas_sat_iff_mod_N_sat: \<open>satisfiable (set_mset (N + simple_clss_theory N)) 
            \<longleftrightarrow> satisfiable (set_mset (N + simple_clss_theory_mod_N N))\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
proof
  assume \<open>?A\<close>
  then obtain I where sat: \<open>I \<Turnstile>sm N + simple_clss_theory N\<close> and 
                     cons: \<open>consistent_interp I\<close> and
                    total: \<open>total_over_m I (set_mset (N + simple_clss_theory N))\<close>
    by (auto simp: satisfiable_def)
  then have H1: \<open>\<forall>C \<in># N. I \<Turnstile> C\<close> and H2: \<open>\<forall>C \<in># simple_clss_theory N. I \<Turnstile> C\<close>
    by (auto simp: true_clss_def)
  have \<open>\<forall>C \<in># simple_clss_theory_mod_N N. I \<Turnstile> C\<close> 
  proof
    fix C
    assume \<open>C \<in># simple_clss_theory_mod_N N\<close>
    then have ent: \<open>(N + simple_clss_theory N) \<Turnstile>pm C\<close> and 
             atms: \<open>atms_of C \<subseteq> atms_of_mm N\<close>
      by (auto simp: set_mset_simple_clss_theory_mod_N simple_clss_def)
    have \<open>atms_of C \<subseteq> atm_of ` I\<close>
      using atms total 
      by (metis atms_of_s_def mset_subset_eq_add_left set_mset_mono subsetD subsetI total_over_m_atms_incl total_over_m_subset) 
    then show \<open>I \<Turnstile> C\<close> 
      using cons ent sat true_clss_cls_def total 
      by (metis Un_subset_iff atms_of_ms_singleton atms_of_ms_union atms_of_s_def total_over_m_alt_def)
  qed
  then have \<open>I \<Turnstile>sm N + simple_clss_theory_mod_N N\<close>
    using sat true_clss_def by fastforce 
  then show \<open>?B\<close>
    using cons by (meson satisfiable_carac' satisfiable_def)  
next
  assume \<open>?B\<close>
  then show \<open>?A\<close>
    unfolding satisfiable_def
    using simple_clss_theory_subset_ms_mod_N 
    by (meson set_mset_mono subset_mset.add_left_mono total_over_m_subset true_clss_mono)
qed

subsection \<open>Theory solvers\<close>
text 
\<open>
  The following definition is supposed to give a unified interface of \<T>_solver implementations
  for both naive DPLL(\<T>) and CDCL(\<T>). Given a consistent trail it provides the following:
    \<triangleright> When the \<T>_solver returns \<^term>\<open>None\<close> on a total trail, we have \<T>-consistenty
    \<triangleright> When the \<T>_solver returns \<^term>\<open>Some \<eta>\<close> on a potentially partial trail, \<eta> is \<T>-inconsistent 
      and its negation is a theory entailed clause.
  For DPLL(\<T>) the distinction between \<^term>\<open>None\<close> and \<^term>\<open>Some\<close> is enough, while for CDCL(\<T>) the
  clause obtained from \<eta> is the clause the solver may learn in that case. Any decision procedure
  for consistency can simply choose \<eta> to be the entire trail to obtain a trivial learned clause.
  We can also take the decision clause, as it is entailed by the theory modulo N. Smaller 
  explanations only improve the learned clause and the search without changing correctness.

  NOTE:
  My old definition always used \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> for both
  branches. In fact, I can show that for the MIA solver this holds. However, we lose nothing by
  weakening the definition to total trails. The MIA solver will still always find inconsistencies
  for any partial trail, changing the definition therefore simply admits more solvers than before.
  I got this idea while thinking about QF_UF and incremental simplex and potential issues with that. 

  TODO: Rewrite this subsection after \<T>_solver interface refactor
\<close>

definition \<T>_solver_sound :: \<open>'v solver\<^sub>\<T> \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>\<T>_solver_sound \<T>_solver N \<longleftrightarrow> (\<forall>Ms \<eta>. consistent_interp (set Ms)
         \<longrightarrow> atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)
         \<longrightarrow> \<T>_solver Ms = Some \<eta> 
         \<longrightarrow> set \<eta> \<subseteq> set Ms
              \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P)
              \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #})\<close>

lemma \<T>_solver_soundI: 
  assumes \<open>\<And>Ms \<eta>. consistent_interp (set Ms)
         \<Longrightarrow> atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)
         \<Longrightarrow> \<T>_solver Ms = Some \<eta>
         \<Longrightarrow> set \<eta> \<subseteq> set Ms
              \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P)
              \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
  shows \<open>\<T>_solver_sound \<T>_solver N\<close>
  using assms by (auto simp: \<T>_solver_sound_def)

lemma \<T>_solver_soundD:
  assumes \<open>\<T>_solver_sound \<T>_solver N\<close> and
          \<open>consistent_interp (set Ms)\<close> and
          \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
          \<open>\<T>_solver Ms = Some \<eta>\<close>
  shows \<open>set \<eta> \<subseteq> set Ms \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P) \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
  using assms by (auto simp: \<T>_solver_sound_def split: option.splits)

definition \<T>_solver_complete :: \<open>'v solver\<^sub>\<T> \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>\<T>_solver_complete \<T>_solver N \<longleftrightarrow> (\<forall>Ms. consistent_interp (set Ms)
         \<longrightarrow> atm_of ` set Ms = atms_of_mm (clss_of N)
         \<longrightarrow> \<T>_solver Ms = None
         \<longrightarrow> set Ms \<Turnstile>\<^sub>\<T> P)\<close>

lemma \<T>_solver_completeI:
  assumes \<open>\<And>Ms. consistent_interp (set Ms)
         \<Longrightarrow> atm_of ` set Ms = atms_of_mm (clss_of N)
         \<Longrightarrow> \<T>_solver Ms = None
         \<Longrightarrow> set Ms \<Turnstile>\<^sub>\<T> P\<close>
  shows \<open>\<T>_solver_complete \<T>_solver N\<close>
  using assms by (auto simp: \<T>_solver_complete_def)

lemma \<T>_solver_completeD:
  assumes \<open>\<T>_solver_complete \<T>_solver N\<close> and
          \<open>consistent_interp (set Ms)\<close> and
          \<open>atm_of ` set Ms = atms_of_mm (clss_of N)\<close> and
          \<open>\<T>_solver Ms = None\<close>
  shows \<open>set Ms \<Turnstile>\<^sub>\<T> P\<close>
  using assms by (auto simp only: \<T>_solver_complete_def split: option.splits)

definition \<T>_solver_correct :: \<open>'v solver\<^sub>\<T> \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>\<T>_solver_correct \<T>_solver N \<longleftrightarrow> ((\<T>_solver_sound \<T>_solver N) \<and> (\<T>_solver_complete \<T>_solver N))\<close>

lemma \<T>_solver_correctI:
  assumes \<open>\<T>_solver_sound \<T>_solver N\<close> and
          \<open>\<T>_solver_complete \<T>_solver N\<close>
        shows \<open>\<T>_solver_correct \<T>_solver N\<close>
  using assms by (auto simp: \<T>_solver_correct_def)

lemma \<T>_solver_correct_sound:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>\<T>_solver_sound \<T>_solver N\<close>
  using assms by (auto simp: \<T>_solver_correct_def)

lemma \<T>_solver_correctD1:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close> and
          \<open>consistent_interp (set Ms)\<close> and
          \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
          \<open>\<T>_solver Ms = Some \<eta>\<close>
  shows \<open>set \<eta> \<subseteq> set Ms \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P) \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
  using assms \<T>_solver_correct_sound by (auto simp: \<T>_solver_sound_def split: option.splits)

lemma \<T>_solver_correct_complete:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close>
  shows \<open>\<T>_solver_complete \<T>_solver N\<close>
  using assms by (auto simp: \<T>_solver_correct_def)

lemma \<T>_solver_correctD2:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close> and
          \<open>consistent_interp (set Ms)\<close> and
          \<open>atm_of ` set Ms = atms_of_mm (clss_of N)\<close> and
          \<open>\<T>_solver Ms = None\<close>
  shows \<open>set Ms \<Turnstile>\<^sub>\<T> P\<close>
  using assms \<T>_solver_correct_complete 
  by (auto simp only: \<T>_solver_complete_def split: option.splits)

end

end