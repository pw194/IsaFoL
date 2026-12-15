theory Theory_Intf
  imports Entailment_Definition.Partial_Annotated_Herbrand_Interpretation
begin

section \<open>Auxiliary things (TODO: Maybe move these)\<close>

type_synonym 'v solver\<^sub>\<T> = \<open>('v literal list \<Rightarrow> 'v literal list option)\<close>

abbreviation clss_of :: \<open>'v literal list list \<Rightarrow> 'v clauses\<close> where
  \<open>clss_of N \<equiv> mset (map mset N)\<close>

lemma set_lit_of_is_lits_of_l: \<open>set (map lit_of Ms) = lits_of_l Ms\<close> 
  by (simp add: lits_of_def)

section \<open>The theory context locale\<close>
text 
\<open>
  As a first attempt, I use a theory_problem locale in order to talk about theory entailment and
  consistency. This locale is very abstract. We use it to describe the extension of our clause set 
  by additional clauses that are entailed by the theory problem \<open>P\<close>. Our \<open>P\<close> contains all the
  necessary information of our theory to define the notion of consistency and entailment.

    \<triangleright> theory_entails_clauses tells us if the theory entails all clauses of \<open>N\<close>
    \<triangleright> theory_check tells us if an assignment \<open>I\<close> is consistent in the theory

  Further, the current three locale assumptions:

    \<triangleright> theory_check_sound: says that an assignment \<open>I\<close> that is \<T>-consistent must propositionally
                          satisfy a theory entailed clause that is fully defined in \<open>I\<close>.

    \<triangleright> theory_model_found_or_conflict: tells us that a \<T>-inconsistency of a finite assignment \<open>I\<close>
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
  Given a theory problem \<open>P\<close> and clause set \<open>N\<close>, we define the extension of \<open>N\<close> with respect to \<open>P\<close>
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
  by (auto simp: distinct_mset_set_def set_mset_simple_clss_theory simple_clss_def)

text 
\<open>
  This lemma is particularly useful because it allows us to obtain a violated theory lemma
  based on the \<T>-inconsistency of the trail, as later determined by the \<T>-solver.
\<close>
lemma theory_conflict_trail:
  assumes cons: \<open>consistent_interp (lits_of_l M)\<close> and conf: \<open>\<not> lits_of_l M \<Turnstile>\<^sub>\<T> P\<close>
  obtains C where \<open>(M \<Turnstile>as CNot C)\<close> \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#})\<close> \<open>(C \<in> simple_clss (atm_of ` lits_of_l M))\<close>
  using assms proof - \<comment> \<open>We can use the locale assumption to obtain the conflict for a suitable N\<close>
  let ?N = \<open>mset (map (\<lambda>L. {#lit_of L#}) M)\<close> \<comment> \<open>Our N are the units on the trail\<close>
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
thm image_mono subset_trans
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
  The definition \<open>satisfiable\<^sub>\<T>\<close> tells us that there exists an assignment \<open>I\<close> such that
    \<triangleright> We can propositionally satisfy the clauses
    \<triangleright> Our \<T>-solver accepts the assignment (in other words, it is \<T>-consistent)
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
  proof (elim disjE) \<comment> \<open>Our conflict is either in N or a theory lemma\<close>
    assume \<open>\<not> I \<Turnstile> C\<close> and \<open>C \<in># N\<close>
    then show \<open>False\<close> \<comment> \<open>A propositional conflict in N closes immediately\<close>
      using sat true_clss_def by auto 
  next
    assume cnot: \<open>\<not> I \<Turnstile> C\<close> and simple: \<open>C \<in># simple_clss_theory N\<close>
    then have tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {# C #}\<close>
      using set_mset_simple_clss_theory by auto
    then show \<open>False\<close> \<comment> \<open>A theory lemma conflict closes by new locale assumption\<close>
      using cnot theory_model_sound[OF check tent] atms
          set_mset_simple_clss_theory simple simple_clssE by fastforce 
  qed
qed

text \<open>This is the contraposition of the previous lemma written down explicitly\<close>
lemma satisfiable\<^sub>\<T>_is_satisfiable_with_lemmas: 
  assumes \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
  shows \<open>satisfiable (set_mset (N + simple_clss_theory N))\<close>
    using assms unsatisfiable_with_lemmas_unsatisfiable\<^sub>\<T> by auto

subsection \<open>Theory solvers\<close>
text 
\<open>
  The following definition is supposed to give a unified interface of \<T>_solver implementations
  for both naive DPLL(\<T>) and CDCL(\<T>). Given a consistent trail it provides the following:
    \<triangleright> When the \<T>_solver returns \<^term>\<open>None\<close> on a total trail, we have \<T>-consistenty
    \<triangleright> When the \<T>_solver returns \<^term>\<open>Some \<eta>\<close> on a potentially partial trail, \<eta> is \<T>-inconsistent 
      and its negation is a theory entailed clause.
  For DPLL(\<T>) the distinction between \<^term>\<open>None\<close> and \<^term>\<open>Some\<close> is enough, while for CDCL(\<T>) the
  clause obtained from \<eta> is the clause the solver learns in that case. Any decision procedure
  for consistency can simply choose \<eta> to be the entire trail to obtain a trivial learned clause.
  We can also simply take the decisions. Smaller explanations only improve the learned clause and 
  the search.

  NOTE:
  My old definition always used \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> for both
  branches. In fact, I can show that for the MIA solver this holds. However, we lose nothing by
  weakening the definition to total trails. The MIA solver will still always find inconsistencies
  for any partial trail, changing the definition therefore simply admits more solvers than before.
  I got this idea while thinking about QF_UF and incremental simplex and potential issues with that. 
  This removes options of optimization (e.g. early stops, which MIA still supports) but is not that 
  important right now as we usually let the solver run to a total trail anyways.

  TODO:
  The validity condition \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close> follows from the theory
  inconsistency and might fit better to be a property of the instantiating theory, rather than
  inside the solver correctness definition.
  
\<close>
definition \<T>_solver_correct :: \<open>'v solver\<^sub>\<T> \<Rightarrow> 'v literal list list \<Rightarrow> bool\<close> where
  \<open>\<T>_solver_correct \<T>_solver N \<longleftrightarrow>
     (\<forall>Ms. consistent_interp (set Ms)
         \<longrightarrow> atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)
         \<longrightarrow> (case \<T>_solver Ms of
               None \<Rightarrow> (atm_of ` set Ms = atms_of_mm (clss_of N) \<longrightarrow> set Ms \<Turnstile>\<^sub>\<T> P)
             | Some \<eta> \<Rightarrow> set \<eta> \<subseteq> set Ms
                        \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P)
                        \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}))\<close>

lemma \<T>_solver_correctI:
  assumes none: \<open>\<And>Ms. consistent_interp (set Ms) \<Longrightarrow>
                      atm_of ` set Ms = atms_of_mm (clss_of N) \<Longrightarrow>
                      \<T>_solver Ms = None \<Longrightarrow> set Ms \<Turnstile>\<^sub>\<T> P\<close> and
          some: \<open>\<And>Ms \<eta>. consistent_interp (set Ms) \<Longrightarrow>
                      atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N) \<Longrightarrow>
                      \<T>_solver Ms = Some \<eta> \<Longrightarrow>
                      set \<eta> \<subseteq> set Ms \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P) \<and>
                      P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
  shows \<open>\<T>_solver_correct \<T>_solver N\<close>
  unfolding \<T>_solver_correct_def
proof (intro allI impI)
  fix Ms
  assume cons: \<open>consistent_interp (set Ms)\<close> and
         atms: \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close>
  show \<open>case \<T>_solver Ms of
          None \<Rightarrow> (atm_of ` set Ms = atms_of_mm (clss_of N) \<longrightarrow> set Ms \<Turnstile>\<^sub>\<T> P)
        | Some \<eta> \<Rightarrow> set \<eta> \<subseteq> set Ms \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P) \<and>
                   P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
    using none[OF cons] some[OF cons atms] by (cases \<open>\<T>_solver Ms\<close>) auto
qed

lemma \<T>_solver_correctD1:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close> and
          \<open>consistent_interp (set Ms)\<close> and
          \<open>atm_of ` set Ms = atms_of_mm (clss_of N)\<close> and
          \<open>\<T>_solver Ms = None\<close>
  shows \<open>set Ms \<Turnstile>\<^sub>\<T> P\<close>
  using assms by (auto simp only: \<T>_solver_correct_def split: option.splits, blast)

lemma \<T>_solver_correctD2:
  assumes \<open>\<T>_solver_correct \<T>_solver N\<close> and
          \<open>consistent_interp (set Ms)\<close> and
          \<open>atm_of ` set Ms \<subseteq> atms_of_mm (clss_of N)\<close> and
          \<open>\<T>_solver Ms = Some \<eta>\<close>
  shows \<open>set \<eta> \<subseteq> set Ms \<and> \<not> (set \<eta> \<Turnstile>\<^sub>\<T> P) \<and> P \<Turnstile>\<^sub>\<T>\<^sub>s {# mset (remdups (map uminus \<eta>)) #}\<close>
  using assms \<T>_solver_correct_def by fastforce

end

end