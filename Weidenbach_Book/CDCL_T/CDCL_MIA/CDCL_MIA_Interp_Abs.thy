theory CDCL_MIA_Interp_Abs
  imports CDCL_MIA_Interp
begin

section \<open>MIA Interpretation (\<B>2\<T>)\<close>

text 
\<open>
  This interpretation essentially consists of two components P = (Is, \<phi>) where
    \<triangleright> Is is the set of variables that are constrained to \<int>
    \<triangleright> \<phi> is the abstract \<B>2\<T> function. It describes a mapping from some abstract atom type 'v
      into our 'b mia_atom. Later we will instantiate 'v with nat
  Note that I decided against a simple tuple because I am not a big fan of projection functions
  fst and snd everywhere in the code and this way I can immediately get names that fit.
\<close>
datatype ('v, 'b) mia_context_abs = Ctx (ints: \<open>var set\<close>) (\<phi>_of: \<open>'v \<Rightarrow> 'b mia_atom\<close>)

abbreviation \<B>2\<T> :: \<open>('v \<Rightarrow> 'b mia_atom) \<Rightarrow> 'v literal \<Rightarrow> 'b mia_atom literal\<close> where
  \<open>\<B>2\<T> \<phi> L \<equiv> map_literal \<phi> L\<close>

abbreviation \<B>2\<T>_clss :: \<open>('v \<Rightarrow> 'b mia_atom) \<Rightarrow> 'v clause \<Rightarrow> 'b mia_atom clause\<close> where
  \<open>\<B>2\<T>_clss \<phi> C \<equiv> ((\<B>2\<T> \<phi>) `# C)\<close>

subsection \<open>Consistency and entailment\<close>
text \<open>The consistency now talks about 'v, and uses our \<phi> in order to map them to theory terms\<close>
definition theory_consistency_mia_abs :: \<open>'v literal set \<Rightarrow> ('v, 'b) mia_context_abs \<Rightarrow> bool\<close> where
  \<open>theory_consistency_mia_abs I P = theory_consistency_mia ((\<B>2\<T> (\<phi>_of P)) ` I) (ints P)\<close>

text \<open>Similarly, the validity also uses the decoding now.\<close>
definition theory_entails_clauses_mia_abs :: \<open>('v, 'b) mia_context_abs \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> where
  \<open>theory_entails_clauses_mia_abs P N = theory_entails_clauses_mia (ints P) ((\<B>2\<T>_clss (\<phi>_of P)) `# N)\<close>

subsection \<open>Auxiliary lemmers\<close>

lemma B2T_uminus: \<open>(-(\<B>2\<T> \<phi> L)) = ((\<B>2\<T> \<phi> (- L)))\<close>
  by (cases L) auto

lemma B2T_atm_of: \<open>(atm_of ` (\<B>2\<T> (\<phi>_of P) ` I)) = ((\<phi>_of P) ` (atm_of ` I))\<close>
  sorry

lemma B2T_atms_of: \<open>atms_of (\<B>2\<T>_clss \<phi> C) = (\<phi> ` (atms_of C))\<close>
  sorry

subsection \<open>The interpretation\<close>
text \<open>The locale axioms are shown in order of appearance in \<^file>\<open>../Theory_Intf.thy\<close>\<close>
lemma ax1_abs:
  assumes check: \<open>theory_consistency_mia_abs I P\<close> and 
           tent: \<open>theory_entails_clauses_mia_abs P {#C#}\<close> and 
           atms: \<open>atms_of C \<subseteq> atm_of ` I\<close> 
         shows \<open>I \<Turnstile> C\<close>
proof -
  let ?Is = \<open>ints P\<close>
  let ?\<phi> = \<open>\<phi>_of P\<close>
  let ?I = \<open>((\<B>2\<T> (\<phi>_of P)) ` I)\<close>
  have \<open>theory_consistency_mia (\<B>2\<T> (\<phi>_of P) ` I) (ints P)\<close>
    using check unfolding theory_consistency_mia_abs_def by auto
  moreover have \<open>theory_entails_clauses_mia (ints P) {#map_clause (\<phi>_of P) C#}\<close>
    using tent unfolding theory_entails_clauses_mia_abs_def theory_entails_clauses_mia_def by auto
  moreover have \<open>atms_of (\<B>2\<T>_clss (\<phi>_of P) C) \<subseteq> atm_of ` \<B>2\<T> (\<phi>_of P) ` I\<close>
    using atms by (simp add: B2T_atm_of B2T_atms_of image_mono) 
  ultimately have \<open>\<B>2\<T> (\<phi>_of P) ` I \<Turnstile> \<B>2\<T>_clss (\<phi>_of P) C\<close>
    using ax1[of ?I ?Is \<open>\<B>2\<T>_clss ?\<phi> C\<close>] by auto
  then show ?thesis
    sorry
qed

lemma ax2_abs:
  assumes cons: \<open>consistent_interp I\<close> and 
           fin: \<open>finite I\<close> 
         shows \<open>theory_consistency_mia_abs I P \<or> (\<exists>C. I \<Turnstile>s CNot C \<and> theory_entails_clauses_mia_abs P {#C#} \<and> C \<in> simple_clss (atm_of ` I))\<close>
proof (cases \<open>theory_consistency_mia_abs I P\<close>)
  case True
  then show ?thesis by auto
next
  let ?Is = \<open>ints P\<close>
  let ?\<phi> = \<open>\<phi>_of P\<close>
  let ?I = \<open>((\<B>2\<T> (\<phi>_of P)) ` I)\<close>
  case False
  then show ?thesis 
    unfolding theory_consistency_mia_abs_def theory_consistency_mia_def
  proof(intro disjI2)
    let ?C = \<open>{#- L. L \<in># mset_set I#}\<close> \<comment> \<open>Is a prop. conflict, theory entailed and simple\<close>
    assume A1: \<open>\<not> (\<exists>v \<beta>. (wf_integral v ?Is) \<and> (\<forall>L \<in> ?I. holds_lit v \<beta> L))\<close>
    have cnot: \<open>I \<Turnstile>s CNot ?C\<close> using cons by (simp add: fin true_clss_def_iff_negation_in_model) 
    have atmsub: \<open>atms_of ?C \<subseteq> atm_of ` I\<close> using fin by (metis atms_of_def atms_of_pNeg finite_set_mset_mset_set pNeg_def set_eq_subset)
    have dis: \<open>distinct_mset ?C\<close> by (metis distinct_mset_pNeg_iff is_mset_set pNeg_def)
    have taut: \<open>\<not>tautology ?C\<close> using assms(1) cnot consistent_CNot_not_tautology by blast 
    have tent: \<open>theory_entails_clauses_mia_abs P {#?C#}\<close> \<comment> \<open>The main proof obligation is the entailment\<close>
      unfolding theory_entails_clauses_mia_abs_def theory_entails_clauses_mia_def
      proof(intro allI impI ballI)
      fix v \<beta> C
      assume A2: \<open>wf_integral v ?Is\<close> and
        C: \<open>C\<in>#map_clause (\<phi>_of P) `# {#uminus `# mset_set I#}\<close>
      have \<open>\<exists>L \<in># ?C. holds_lit v \<beta> (\<B>2\<T> ?\<phi> L)\<close>
      proof (rule ccontr)
        have H: \<open>\<forall>L \<in># ?C. - L \<in> I\<close>
          using cnot by (meson true_clss_def_iff_negation_in_model) 
        assume A3: \<open>\<not> ?thesis\<close>
        then have \<open>(\<forall>L\<in>#?C. holds_lit v \<beta> (-(\<B>2\<T> ?\<phi> L)))\<close>
          using holds_lit_neg_implies_uminus by auto
        then have \<open>(\<forall>L\<in>#?C. holds_lit v \<beta> ((\<B>2\<T> ?\<phi> (-L))))\<close>
          by (metis B2T_uminus)
        then have \<open>(\<forall>L \<in> ?I. holds_lit v \<beta> L)\<close> using H
          using assms(2) by force 
        then show \<open>False\<close> \<comment> \<open>can not hold as -L are the literals of I which is \<T> inconsistent\<close>
          using A1 A2 by blast
      qed
      then show \<open>Multiset.Bex C (holds_lit v \<beta>)\<close>
        using C by auto 
    qed
   then show \<open>\<exists>C. I \<Turnstile>s CNot C \<and> theory_entails_clauses_mia_abs P {#C#} \<and> C \<in> simple_clss (atm_of ` I)\<close>
     using atmsub cnot dis taut by (meson distinct_mset_not_tautology_implies_in_simple_clss in_mono simple_clss_mono)
 qed
qed

lemma ax3_abs:
  assumes cons: \<open>consistent_interp I\<close> and 
          atms: \<open>atm_of ` I \<subseteq> atms_of_mm N\<close> and 
         check: \<open>theory_consistency_mia_abs I P\<close> 
  shows \<open>\<exists>J. (theory_consistency_mia_abs J P) \<and> I \<subseteq> J \<and> (atm_of ` J = atms_of_mm N) \<and> consistent_interp J\<close>
proof -
  let ?Is = \<open>ints P\<close>
  let ?\<phi> = \<open>\<phi>_of P\<close>
  let ?I = \<open>((\<B>2\<T> (\<phi>_of P)) ` I)\<close>
  obtain v \<beta> where integral: \<open>(wf_integral v ?Is)\<close> and holds: \<open>(\<forall>L \<in> ?I. holds_lit v \<beta> L)\<close>
    using assms by (auto simp: theory_consistency_mia_abs_def theory_consistency_mia_def)
  let ?J = \<open>I \<union> {L. atm_of L \<in> atms_of_mm N \<and> atm_of L \<notin> (atm_of ` I) \<and> holds_lit v \<beta> (\<B>2\<T> ?\<phi> L)}\<close>
  have H1: \<open>I \<subseteq> ?J\<close> by auto
  have H2: \<open>(atm_of ` ?J = atms_of_mm N)\<close>
  proof
    show \<open>atm_of ` (I \<union> {L. atm_of L \<in> atms_of_mm N \<and> atm_of L \<notin> atm_of ` I \<and> holds_lit v \<beta> (\<B>2\<T> ?\<phi> L)}) \<subseteq> atms_of_mm N\<close>
      using assms(2) by fastforce
    show \<open>atms_of_mm N \<subseteq> atm_of ` (I \<union> {L. atm_of L \<in> atms_of_mm N \<and> atm_of L \<notin> atm_of ` I \<and> holds_lit v \<beta> (\<B>2\<T> ?\<phi> L)})\<close>
    proof 
      fix x
      assume A: \<open>x \<in> atms_of_mm N\<close>
      then show \<open>x \<in> atm_of ` (I \<union> {L. atm_of L \<in> atms_of_mm N \<and> atm_of L \<notin> atm_of ` I \<and> holds_lit v \<beta> (\<B>2\<T> ?\<phi> L)})\<close>
        proof (cases \<open>x \<in> atm_of ` I\<close>)
          case True
          then show ?thesis
            by blast 
        next
          case False
          have \<open>holds_lit v \<beta> (\<B>2\<T> ?\<phi> (Pos x)) \<or> holds_lit v \<beta> (\<B>2\<T> ?\<phi> (Neg x))\<close>
            by auto
          then show ?thesis
            using False A by (metis (lifting) Un_iff imageI literal.sel(1,2) mem_Collect_eq) 
        qed
      qed
    qed
  have all: \<open>\<forall>L \<in> ?J. holds_lit v \<beta> (\<B>2\<T> ?\<phi> L)\<close>
    using holds by fastforce 
  then have H3: \<open>consistent_interp ?J\<close>
    unfolding consistent_interp_def using holds_lit_contradiction
    by (metis (mono_tags, lifting) B2T_uminus) 
  then have H4: \<open>theory_consistency_mia_abs ?J P\<close>
    unfolding theory_consistency_mia_abs_def theory_consistency_mia_def using all integral
    by blast 
  show \<open>\<exists>J. theory_consistency_mia_abs J P \<and> I \<subseteq> J \<and> atm_of ` J = atms_of_mm N \<and> consistent_interp J\<close>
    using H2 H3 H4 by blast
qed

end