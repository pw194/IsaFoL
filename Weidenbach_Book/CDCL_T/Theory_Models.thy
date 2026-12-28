theory Theory_Models
  imports Theory_Intf
begin

section \<open>The theory_models locale\<close>

text 
\<open>
  The intention behind this locale was to remove code and proof duplication for instantiating the
  theory. Note that the locale itself came up by a chat with a LLM in order to refactor the code.
  All the proofs in here are done by me, but the locale header was suggested by the AI.

  The idea is to describe a theory as two things:
    \<triangleright> A set of models
    \<triangleright> The notion of when an atom of the theory is true under a given model
  Anything else can be derived by these two concepts, and it let me do the theory_context locale
  proofs just once, inside this single file, simply because we can show a sublocale relation.
\<close>

locale theory_models =
  fixes models :: \<open>'m set\<close> and 
     holds_atm :: \<open>'m \<Rightarrow> 'v \<Rightarrow> bool\<close>
begin

subsection \<open>Literals\<close>

text \<open>Based on holds_atm, we can lift the definition to literals. \<sigma> stands for a model from here on\<close>
definition holds_lit :: \<open>'m \<Rightarrow> 'v literal \<Rightarrow> bool\<close> where
  \<open>holds_lit \<sigma> = (\<lambda>L. case L of (Pos a) \<Rightarrow> (holds_atm \<sigma> a) | (Neg a) \<Rightarrow> (\<not> (holds_atm \<sigma> a)))\<close>

lemma holds_lit_simps[simp]:
  \<open>holds_lit \<sigma> (Pos a) = holds_atm \<sigma> a\<close>
  \<open>holds_lit \<sigma> (Neg a) = (\<not> holds_atm \<sigma> a)\<close>
  by (auto simp: holds_lit_def)

lemma holds_lit_contradiction:
  assumes \<open>holds_lit \<sigma> L\<close> and 
          \<open>holds_lit \<sigma> (-L)\<close>
  shows \<open>False\<close>
  using assms by (cases L) auto

lemma holds_lit_neg_implies_uminus:
  assumes \<open>\<not> holds_lit \<sigma> L\<close>
  shows \<open>holds_lit \<sigma> (-L)\<close>
  using assms by (cases L) auto

lemma holds_lit_valid: \<open>holds_lit \<sigma> L \<or> holds_lit \<sigma> (-L)\<close>
  by (cases L) auto

subsection \<open>Consistency and Entailment\<close>

definition theory_consistency :: \<open>'v literal set \<Rightarrow> 'm set \<Rightarrow> bool\<close> where
  \<open>theory_consistency I P = (\<exists>\<sigma> \<in> P. \<forall>L \<in> I. holds_lit \<sigma> L)\<close>

abbreviation consistency :: \<open>'v literal set \<Rightarrow> bool\<close> where
  \<open>consistency I \<equiv> theory_consistency I models\<close>

definition theory_entails :: \<open>'m set \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> where
  \<open>theory_entails P N = (\<forall>\<sigma> \<in> P. \<forall>C \<in># N. \<exists>L \<in># C. holds_lit \<sigma> L)\<close>

abbreviation entails :: \<open>'v clauses \<Rightarrow> bool\<close> where
  \<open>entails N \<equiv> theory_entails models N\<close>

text \<open>Previously, this was a MIA lemma, but we can just embedd it into this locale\<close>
lemma theory_inconsistent_negation_valid:
  assumes \<open>\<not> theory_consistency I P\<close> and 
          \<open>set_mset C = uminus ` I\<close>
  shows \<open>theory_entails P {#C#}\<close>
proof(rule ccontr)
  assume \<open>\<not> theory_entails P {#C#}\<close>
  then obtain \<sigma> where all: \<open>(\<forall>L \<in># C. \<not> (holds_lit \<sigma> L))\<close> and in_P: \<open>\<sigma> \<in> P\<close>
    by (auto simp: theory_entails_def)
  then have \<open>(\<forall>L \<in># C. (holds_lit \<sigma> (- L)))\<close>
    using holds_lit_valid by auto
  then have \<open>theory_consistency I P\<close> 
    using assms in_P by (auto simp: theory_consistency_def holds_lit_def)
  then show \<open>False\<close> using assms(1) by auto
qed

subsection \<open>theory_context assumptions\<close>

text 
\<open>
  Here I now prove the theory_context assumptions, before establishing the sublocale relation.
  Prior to this file, I did this all in my MIA development, but now we have one generic location to
  do it, which serves nicely for multiple theories.
\<close>

(*First locale assumption*)
lemma model_sound:
  assumes check: \<open>theory_consistency I P\<close> and
           tent: \<open>theory_entails P {#C#}\<close> and
           atms: \<open>atms_of C \<subseteq> atm_of ` I\<close>
  shows \<open>I \<Turnstile> C\<close>
proof (rule ccontr)
  obtain \<sigma> where model: \<open>\<forall>L \<in> I. holds_lit \<sigma> L\<close>
    using check by (auto simp: theory_consistency_def)
  assume \<open>\<not> I \<Turnstile> C\<close>
  then have all: \<open>\<forall>L \<in># C. -L \<in> I\<close>
    using atms by (auto simp: atms_of_def true_cls_def 
                        dest!: in_set_image_subsetD atm_of_in_atm_of_set_in_uminus) 
  then show \<open>False\<close>
    using model all assms holds_lit_contradiction 
    by (fastforce simp: theory_consistency_def theory_entails_def)
qed

(*Second locale assumption*)
lemma model_found_or_conflict:
  assumes cons: \<open>consistent_interp I\<close> and 
           fin: \<open>finite I\<close>
  shows \<open>theory_consistency I P \<or>
    (\<exists>C. I \<Turnstile>s CNot C \<and> theory_entails P {#C#} \<and> C \<in> simple_clss (atm_of ` I))\<close> (is \<open>?A \<or> ?B\<close>)
proof (cases \<open>theory_consistency I P\<close>)
  case True
  then show ?thesis by auto
next
  case False
  then show ?thesis
  proof (intro disjI2)
    let ?C = \<open>{#- L. L \<in># mset_set I#}\<close>
    have cnot: \<open>I \<Turnstile>s CNot ?C\<close> using cons 
      by (simp add: fin true_clss_def_iff_negation_in_model)
    have H: \<open>\<forall>\<sigma> \<in> P. \<exists>L \<in> I. \<not>holds_lit \<sigma> L\<close>
      using False by (auto simp: theory_consistency_def)
    have simple: \<open>?C \<in> simple_clss (atm_of ` I)\<close>
    proof -
      have atmsub: \<open>atms_of ?C \<subseteq> atm_of ` I\<close> using fin
        by (auto simp: atms_of_def)
      moreover have dis: \<open>distinct_mset ?C\<close> 
        by (metis distinct_mset_pNeg_iff is_mset_set pNeg_def)
      moreover have taut: \<open>\<not>tautology ?C\<close>
        using cons consistent_interp_tuatology_mset_set fin by auto 
      ultimately show ?thesis by (auto simp: simple_clss_def)
    qed
    have tent: \<open>theory_entails P {#?C#}\<close>   
      using H fin holds_lit_valid by (fastforce simp: theory_entails_def)
    show \<open>?B\<close> using cnot simple tent 
      by auto
  qed
qed

lemma atms_extension: 
  assumes \<open>atm_of ` I \<subseteq> atms_of_mm N\<close>
  shows \<open>atm_of ` (I \<union> {L. atm_of L \<in> atms_of_mm N \<and> atm_of L \<notin> (atm_of ` I) \<and> holds_lit \<sigma> L}) = atms_of_mm N\<close> (is \<open>?A = ?B\<close>)
proof
  show \<open>?A \<subseteq> ?B\<close>
    using assms by auto 
next
  show \<open>?B \<subseteq> ?A\<close>
  proof
    fix x
    assume A: \<open>x \<in> ?B\<close>
    have \<open>holds_lit \<sigma> (Pos x) \<or> holds_lit \<sigma> (Neg x)\<close>       
      by auto
    then show \<open>x \<in> ?A\<close>
      proof (cases \<open>x \<in> atm_of ` I\<close>)        
        case True
          then show ?thesis      
            by auto 
      next        
        case False
        have \<open>holds_lit \<sigma> (Pos x) \<or> holds_lit \<sigma> (Neg x)\<close>       
          by auto
        then show ?thesis  
          using False A by (metis (lifting) Un_iff imageI literal.sel(1,2) mem_Collect_eq) 
    qed
  qed
qed

(*Third locale assumption*)
lemma model_extendable:
  assumes cons: \<open>consistent_interp I\<close> and
          atms: \<open>atm_of ` I \<subseteq> atms_of_mm N\<close> and
         check: \<open>theory_consistency I P\<close>
  shows \<open>\<exists>J. theory_consistency J P \<and> I \<subseteq> J \<and> atm_of ` J = atms_of_mm N \<and> consistent_interp J\<close>
proof -
  obtain \<sigma> where model: \<open>\<forall>L \<in> I. holds_lit \<sigma> L\<close> and inP: \<open>\<sigma> \<in> P\<close>
    using check by (auto simp: theory_consistency_def)
  let ?J = \<open>I \<union> {L. atm_of L \<in> atms_of_mm N \<and> atm_of L \<notin> (atm_of ` I) \<and> holds_lit \<sigma> L}\<close>
  have H1: \<open>I \<subseteq> ?J\<close> by auto
  have H2: \<open>(atm_of ` ?J = atms_of_mm N)\<close>
    using atms_extension assms by auto
  have all: \<open>\<forall>L \<in> ?J. holds_lit \<sigma> L\<close>
    using model by auto 
  then have H3: \<open>consistent_interp ?J\<close>
    using holds_lit_contradiction unfolding consistent_interp_def by blast
  then have H4: \<open>theory_consistency ?J P\<close>
    unfolding theory_consistency_def
  using model inP by (auto intro!: bexI[of _ \<sigma>])
  then show ?thesis using H2 H3 H4 by auto
qed

subsection \<open>Sublocale proof\<close>

sublocale theory_context theory_entails theory_consistency models
  apply unfold_locales
  subgoal using model_sound by auto
  subgoal using model_found_or_conflict by auto
  subgoal using model_extendable by auto
  done

subsection \<open> Theory Satisfiability in terms of models\<close>

text 
\<open>
  Here I show that my definition of \<^term>\<open>satisfiable\<^sub>\<T>\<close> corresponds to the existence of a model
  that satisfies every clause in N. This is with respect to the \<^term>\<open>holds_lit\<close> definition, which
  should give theory semantics to a literal given a theory model.
\<close>
theorem satisfiable\<^sub>\<T>_iff_model:
  \<open>satisfiable\<^sub>\<T> (set_mset N) \<longleftrightarrow> (\<exists>\<sigma> \<in> models. \<forall>C \<in># N. \<exists>L \<in># C. holds_lit \<sigma> L)\<close>
proof 
  assume \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
  then obtain I where sat: \<open>I \<Turnstile>sm N\<close> and 
                    check: \<open>theory_consistency I models\<close> and 
                     cons: \<open>consistent_interp I\<close> and 
                     atms: \<open>atm_of ` I = atms_of_mm N\<close>
    by (auto simp: satisfiable\<^sub>\<T>_def)
  then obtain \<sigma> where model: \<open>(\<forall>L \<in> I. holds_lit \<sigma> L)\<close> and inP: \<open>\<sigma> \<in> models\<close>
    using check by (auto simp: theory_consistency_def)
  show \<open>\<exists>\<sigma>\<in>models. \<forall>C\<in>#N. \<exists>L\<in>#C. holds_lit \<sigma> L\<close>
  proof (rule bexI[of _ \<sigma>])
    show \<open>\<forall>C\<in>#N. \<exists>L\<in>#C. holds_lit \<sigma> L\<close>
    proof (rule ccontr)
      assume \<open>\<not> (\<forall>C\<in>#N. \<exists>L\<in>#C. holds_lit \<sigma> L)\<close>
      then obtain D where inN: \<open>D \<in># N\<close> and all: \<open>\<forall>L\<in>#D. \<not> holds_lit \<sigma> L\<close>
        by auto 
      then show \<open>False\<close>
        using sat model inP 
        by (auto simp: true_clss_def true_cls_def split: literal.splits)
    qed
    show \<open>\<sigma> \<in> models\<close> 
      using inP by auto
  qed
next
  assume \<open>\<exists>\<sigma>\<in>models. \<forall>C\<in>#N. \<exists>L\<in>#C. holds_lit \<sigma> L\<close>
  then obtain \<sigma> where model: \<open>(\<forall>C\<in>#N. \<exists>L\<in>#C. holds_lit \<sigma> L)\<close> and inP: \<open>\<sigma> \<in> models\<close>
    by (auto simp: theory_consistency_def)
  let ?I = \<open>{L | L. (atm_of L \<in> atms_of_mm N) \<and> holds_lit \<sigma> L}\<close>
  have 1: \<open>?I \<Turnstile>sm N\<close>
    by (simp add: in_implies_atm_of_on_atms_of_ms model true_cls_def true_clss_def) 
  have 2: \<open>theory_consistency ?I models\<close>
    using model inP theory_consistency_def by fastforce
  have 3: \<open>consistent_interp ?I\<close>
    using consistent_interp_def holds_lit_contradiction by auto 
  have 4: \<open>atm_of ` ?I = atms_of_mm N\<close>
  proof
    show \<open>atm_of ` {L |L. atm_of L \<in> atms_of_mm N \<and> holds_lit \<sigma> L} \<subseteq> atms_of_mm N\<close>
    proof
      fix x
      assume \<open>x \<in> atm_of ` {L |L. atm_of L \<in> atms_of_mm N \<and> holds_lit \<sigma> L}\<close>
      then show \<open>x \<in> atms_of_mm N\<close> by auto
    qed
  next
    show \<open>atms_of_mm N \<subseteq> atm_of ` {L |L. atm_of L \<in> atms_of_mm N \<and> holds_lit \<sigma> L}\<close>
    proof
      fix x
      assume \<open>x \<in> atms_of_mm N\<close>
      then show \<open>x \<in> atm_of ` {L |L. atm_of L \<in> atms_of_mm N \<and> holds_lit \<sigma> L}\<close>
      proof (cases \<open>holds_lit \<sigma> (Pos x)\<close>)
        case True
        then have \<open>Pos x \<in> {L |L. atm_of L \<in> atms_of_mm N \<and> holds_lit \<sigma> L}\<close>
          using \<open>x \<in> atms_of_mm N\<close> by auto
        then show ?thesis
          by (metis (no_types, lifting) literal.sel(1) rev_image_eqI) 
      next
        case False
        then have \<open>holds_lit \<sigma> (Neg x)\<close>
          using holds_lit_neg_implies_uminus[of \<sigma> \<open>Pos x\<close>] by auto
        then have \<open>Neg x \<in> {L |L. atm_of L \<in> atms_of_mm N \<and> holds_lit \<sigma> L}\<close>
          using \<open>x \<in> atms_of_mm N\<close> by auto
        then show ?thesis
          by (metis (no_types, lifting) atm_of_in_atm_of_set_iff_in_set_or_uminus_in_set literal.sel(2)) 
      qed
    qed
  qed
  show \<open>satisfiable\<^sub>\<T> (set_mset N)\<close>
    unfolding satisfiable\<^sub>\<T>_def 
    using 1 2 3 4 by auto 
qed

end

end