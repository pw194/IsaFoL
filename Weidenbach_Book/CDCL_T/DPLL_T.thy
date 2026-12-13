theory DPLL_T
imports Theory_Intf CDCL.DPLL_W
begin

section \<open>Abstract DPLL(\<T>)\<close>
text 
\<open>
  This file offers a simple formalization of an abstract DPLL(\<T>) calculus. Note that we mean DPLL
  in the sense of naive backtracking and no clause learning. Unlike a lot of papers and SMT
  literature, we distinguish between DPLL as the naive backtracking version and CDCL as the modern
  clause learning procedure. Moreover we always consider a given, fixed clause set. Thus our atoms 
  we talk about are finite in nature and we do not currently support adding new atoms.
\<close>

locale dpll\<^sub>\<T> =
  theory_context theory_entails_clauses theory_consistency P
  for
    theory_entails_clauses :: \<open>'p \<Rightarrow> 'v clauses \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<^sub>s\<close> 50) and
    theory_consistency :: \<open>'v literal set \<Rightarrow> 'p \<Rightarrow> bool\<close> (infix \<open>\<Turnstile>\<^sub>\<T>\<close> 50) and
    P :: \<open>'p\<close>
begin
subsection \<open>The rules\<close>
text 
\<open>
  Instead of directly working in the \<^file>\<open>../CDCL/DPLL_W.thy\<close> file and adjusting the rules,
  I try a simulation. Further, the new backtrack rule does not talk about some clause, but
  simply allows to check the consistency of the current trail if at least one decision is present,
  and then backtracks in the case of an inconsistency. That is, my interpretation of DPLL(\<T>) is the
  standard DPLL_W with the addition of passing its (partial) trail to the \<T>_solver. It is clear
  that due to the new rule, invariants break on plain states, as the negated literal is only 
  entailed modulo the theory.
\<close>
inductive dpll\<^sub>\<T> :: \<open>'v dpll\<^sub>W_state \<Rightarrow> 'v dpll\<^sub>W_state \<Rightarrow> bool\<close> where
  dpll\<^sub>W_step: \<open>dpll\<^sub>W S S' \<Longrightarrow>  dpll\<^sub>\<T> S S'\<close> |
  backtrack\<^sub>\<T>: \<open>backtrack_split (trail S) = (M', L # M) 
                \<Longrightarrow> is_decided L 
                \<Longrightarrow> \<not> lits_of_l (trail S) \<Turnstile>\<^sub>\<T> P
                \<Longrightarrow> dpll\<^sub>\<T> S (Propagated (- (lit_of L)) () # M, clauses S)\<close>

lemma dpll\<^sub>\<T>_same_clauses: \<open>dpll\<^sub>\<T> S S' \<Longrightarrow> clauses S = clauses S'\<close>
  by (induction rule: dpll\<^sub>\<T>.induct) (auto simp: dpll\<^sub>W_same_clauses) 

subsection \<open>State extension\<close>
text 
\<open>
  The normal \<^term>\<open>dpll\<^sub>W\<close> state gets extended by adding the theory lemmas to the clauses. I
  call the extension function \<open>state\<^sub>\<T>\<close>. The trail remains the same.
\<close>
definition state\<^sub>\<T> :: \<open>'v dpll\<^sub>W_state \<Rightarrow> 'v dpll\<^sub>W_state\<close> where
  \<open>state\<^sub>\<T> S = (trail S, (clauses S) + (simple_clss_theory (clauses S)))\<close>

lemma state\<^sub>\<T>_trail_equals_state[simp]: \<open>trail (state\<^sub>\<T> S) = trail S\<close>
  by (simp add: state\<^sub>\<T>_def)

lemma state\<^sub>\<T>_clauses_equals_clauses[simp]: \<open>clauses (state\<^sub>\<T> S) = (clauses S + (simple_clss_theory (clauses S)))\<close>
  by (simp add: state\<^sub>\<T>_def)

lemma state\<^sub>\<T>_pair[simp]: \<open>state\<^sub>\<T> (M, N) = (M, N + simple_clss_theory N)\<close>
  by (simp add: state\<^sub>\<T>_def)

lemma state_clauses_subset_state\<^sub>\<T>_clauses: \<open>clauses S \<subseteq># clauses (state\<^sub>\<T> S)\<close>
  by (simp add: state\<^sub>\<T>_def)

lemma atms_of_mm_state\<^sub>\<T>_clauses_equals[simp]:
  \<open>atms_of_mm (clauses (state\<^sub>\<T> S)) = atms_of_mm (clauses S)\<close>
  using atms_of_mm_simple_clss_theory_subset[of \<open>clauses S\<close>] by auto

lemma simple_clss_trail_in_simple_clss_theory:
  assumes inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> S)\<close> and 
         tent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#D#}\<close> and 
       simple: \<open>D \<in> simple_clss (atm_of ` lits_of_l (trail (state\<^sub>\<T> S)))\<close>
  shows \<open>D \<in># simple_clss_theory (clauses (state\<^sub>\<T> S))\<close>
proof -
  have \<open>atms_of D \<subseteq> (atm_of ` lits_of_l (trail (state\<^sub>\<T> S)))\<close> 
    using simple by (simp add: simple_clss_def)  
  also have \<open>... \<subseteq> atms_of_mm (clauses (state\<^sub>\<T> S))\<close> 
    by (rule dpll\<^sub>W_all_inv_dest(2)[OF inv])
  finally have \<open>D \<in> simple_clss (atms_of_mm (clauses (state\<^sub>\<T> S)))\<close>
    using simple by (simp add: simple simple_clss_def)
  then show ?thesis
    by (simp add: tent set_mset_simple_clss_theory)
qed

subsection \<open>Simulation\<close>
text 
\<open>
  We now want to show that a step of our \<^term>\<open>dpll\<^sub>\<T>\<close> transition system corresponds to a step in our
  \<^term>\<open>dpll\<^sub>W\<close> transition system, but where we consider the set of theory lemmas to be part of the
  initial clause set, i.e., we consider the state extension via \<^term>\<open>state\<^sub>\<T>\<close>.
\<close>

lemma dpll\<^sub>W_step_is_state\<^sub>\<T>_step: \<open>dpll\<^sub>W S S' \<Longrightarrow> dpll\<^sub>W (state\<^sub>\<T> S) (state\<^sub>\<T> S')\<close>
proof (induction rule: dpll\<^sub>W.induct) \<comment> \<open>Every rule application is still applicable in the extension\<close>
  case (propagate L C S) note[simp] = propagate
  then have \<open>add_mset L C \<in># clauses (state\<^sub>\<T> S)\<close>
    using state_clauses_subset_state\<^sub>\<T>_clauses[of S] by auto
  moreover have conf: \<open>trail (state\<^sub>\<T> S) \<Turnstile>as CNot C\<close> 
    by auto
  moreover have undef: \<open>undefined_lit (trail (state\<^sub>\<T> S)) L\<close>
    by auto
  ultimately show ?case
    using dpll\<^sub>W.propagate[of L C \<open>state\<^sub>\<T> S\<close>] by auto
next
  case (decided S L) note[simp] = decided
  then have \<open>undefined_lit (trail (state\<^sub>\<T> S)) L\<close> by auto 
  moreover have \<open>atm_of L \<in> atms_of_mm (clauses (state\<^sub>\<T> S))\<close> by auto
  ultimately show ?case
    using dpll\<^sub>W.decided[of \<open>state\<^sub>\<T> S\<close> L] by auto
next
  case (backtrack S M' L M D) note[simp] = backtrack
  then have \<open>backtrack_split (trail (state\<^sub>\<T> S)) = (M', L # M)\<close> by auto
  moreover have \<open>is_decided L\<close> by auto
  moreover have \<open>D \<in># clauses (state\<^sub>\<T> S)\<close> by auto
  moreover have \<open>trail (state\<^sub>\<T> S) \<Turnstile>as CNot D\<close> by auto
  ultimately show ?case
    using dpll\<^sub>W.backtrack[of \<open>state\<^sub>\<T> S\<close> M' L M D] by auto 
qed

lemma dpll\<^sub>W_step_is_state\<^sub>\<T>_step_star: \<open>dpll\<^sub>W\<^sup>*\<^sup>* S S'' \<Longrightarrow> dpll\<^sub>W\<^sup>*\<^sup>* (state\<^sub>\<T> S) (state\<^sub>\<T> S'')\<close>
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by auto
next
  case (step S' S'')
  then show ?case using dpll\<^sub>W_step_is_state\<^sub>\<T>_step[OF step(2)]
    rtranclp.rtrancl_into_rtrancl[of \<open>dpll\<^sub>W\<close>, OF step(3), of \<open>(state\<^sub>\<T> S')\<close>] by auto
qed

lemma dpll\<^sub>\<T>_step_is_dpll\<^sub>W_step:
  \<open>dpll\<^sub>\<T> S S' \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S) \<Longrightarrow> dpll\<^sub>W (state\<^sub>\<T> S) (state\<^sub>\<T> S')\<close>
proof (induction rule: dpll\<^sub>\<T>.induct)
  case (dpll\<^sub>W_step S S') \<comment> \<open>A W-step is trivially a step wrt. \<^term>\<open>state\<^sub>\<T>\<close>\<close>
  then show ?case using dpll\<^sub>W_step_is_state\<^sub>\<T>_step by auto
next
  case (backtrack\<^sub>\<T> S M' L M) \<comment> \<open>A \<T>-backtrack can be shown to be a W backtrack wrt. \<^term>\<open>state\<^sub>\<T>\<close>\<close>
  then obtain D where cnot: \<open>((trail (state\<^sub>\<T> S)) \<Turnstile>as CNot D)\<close> and 
                       ent: \<open>(P \<Turnstile>\<^sub>\<T>\<^sub>s {#D#})\<close> and 
                    simple: \<open>(D \<in> simple_clss (atm_of ` (lits_of_l (trail (state\<^sub>\<T> S)))))\<close>
    using theory_conflict_trail[of \<open>trail (state\<^sub>\<T> S)\<close>] state\<^sub>\<T>_trail_equals_state 
    by (auto simp: dpll\<^sub>W_all_inv_def)
  then have \<open>D \<in># simple_clss_theory (clauses (state\<^sub>\<T> S))\<close>
    using simple_clss_trail_in_simple_clss_theory backtrack\<^sub>\<T>.prems by auto 
  then have cls: \<open>D \<in># clauses (state\<^sub>\<T> S)\<close>
    using atms_of_mm_state\<^sub>\<T>_clauses_equals set_mset_simple_clss_theory by auto
  have trail_decomp: \<open>backtrack_split (trail (state\<^sub>\<T> S)) = (M', L # M)\<close> using backtrack\<^sub>\<T> by auto
  then show ?case 
    using dpll\<^sub>W.backtrack[OF trail_decomp backtrack\<^sub>\<T>(2) cls cnot] by auto
qed

lemma dpll\<^sub>\<T>_star_is_dpll\<^sub>W_star: 
  \<open>dpll\<^sub>\<T>\<^sup>*\<^sup>* S S'' \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S) \<Longrightarrow> dpll\<^sub>W\<^sup>*\<^sup>* (state\<^sub>\<T> S) (state\<^sub>\<T> S'')\<close>
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by auto
next
  case (step S' S'')
  then have run: \<open>dpll\<^sub>W\<^sup>*\<^sup>* (state\<^sub>\<T> S) (state\<^sub>\<T> S')\<close> by auto
  have \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> S')\<close>
    by (rule rtranclp_dpll\<^sub>W_all_inv[OF run step(4)])
  then have \<open>dpll\<^sub>W (state\<^sub>\<T> S') (state\<^sub>\<T> S'')\<close>
    by (rule dpll\<^sub>\<T>_step_is_dpll\<^sub>W_step[OF step(2)])
  then show ?case using rtranclp.rtrancl_into_rtrancl[of \<open>dpll\<^sub>W\<close>, OF run] by auto
qed

subsection \<open>Invariants\<close>
text 
\<open>
  Here are some small facts about \<^term>\<open>dpll\<^sub>W_all_inv\<close> and how \<^term>\<open>dpll\<^sub>\<T>\<close> 
  preserves it on the extended state. Note that some comments in this file implicitly assume
  to talk about states that satisfy the extended-state invariant (via \<^term>\<open>state\<^sub>\<T>\<close>), for brevity.
  The necessity of the (extended) invariant should always be clear from the proofs.
\<close>

lemma dpll\<^sub>W_inv_state\<^sub>\<T>_inv: \<open>dpll\<^sub>W_all_inv S \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S)\<close>
  using all_decomposition_implies_mono[OF set_mset_mono[OF state_clauses_subset_state\<^sub>\<T>_clauses]]
  by (simp add: dpll\<^sub>W_all_inv_def, intro conjI; auto simp: dpll\<^sub>W_all_inv_def)

lemma dpll\<^sub>\<T>_inv: \<open>dpll\<^sub>\<T> S S' \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S) \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S')\<close>
  using dpll\<^sub>W_all_inv[of \<open>state\<^sub>\<T> S\<close> \<open>state\<^sub>\<T> S'\<close>] dpll\<^sub>\<T>_step_is_dpll\<^sub>W_step[of S S'] by auto

lemma dpll\<^sub>\<T>_inv_rtranclp: \<open>dpll\<^sub>\<T>\<^sup>*\<^sup>* S S' \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S) \<Longrightarrow> dpll\<^sub>W_all_inv (state\<^sub>\<T> S')\<close>
  by (induction rule: rtranclp.induct) (auto simp: dpll\<^sub>\<T>_inv)

lemma dpll\<^sub>W_all_inv_state\<^sub>\<T>_init: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> ([], N))\<close>
  by (simp add: dpll\<^sub>W_all_inv_def)

subsection \<open>Termination\<close>
text 
\<open>
  Termination can reuse the existing measure from \<^term>\<open>dpll\<^sub>W\<close>. We show termination by proving 
  the set \<^term>\<open>{(S', S). dpll\<^sub>W_all_inv (state\<^sub>\<T> S) \<and> dpll\<^sub>\<T> S S'}\<close> to be a subset of the 
  well-founded set \<^term>\<open>{(b, a). (state\<^sub>\<T> b, state\<^sub>\<T> a) \<in> {(S', S). dpll\<^sub>W_all_inv S \<and> dpll\<^sub>W S S'}}\<close>
\<close>
lemma wf_dpll\<^sub>\<T>:
  \<open>wf {(S', S). dpll\<^sub>W_all_inv (state\<^sub>\<T> S) \<and> dpll\<^sub>\<T> S S'}\<close>
  by (rule wf_subset[OF wf_if_measure_f[OF wf_dpll\<^sub>W, of \<open>state\<^sub>\<T>\<close>]], 
      use dpll\<^sub>\<T>_step_is_dpll\<^sub>W_step in auto)

subsection \<open>Conclusive states\<close>
text 
\<open>
  A conclusive state is not necessarily final. It tells us that we can already conclude the
  desired property. In our case, for a reachable state that satisfies the extended state invariant,
  if the trail satisfies the clauses and is \<T>-consistent, then we have theory satisfiability. 
  Secondly, if we have only propagations and a conflict, then we can conclude UNSAT from this state
  as shown later. Alternatively to a total model, this enables the idea to implement early stopping,
  before all clause atoms are assigned.
\<close>
definition \<open>conclusive_dpll\<^sub>\<T>_state S \<longleftrightarrow>
  ((trail S \<Turnstile>asm clauses S \<and> lits_of (set (trail S)) \<Turnstile>\<^sub>\<T> P) \<or>
  ((\<forall>L \<in> set (trail S). \<not>is_decided L) \<and> (\<exists>C \<in># clauses (state\<^sub>\<T> S). trail S \<Turnstile>as CNot C)))\<close>

text \<open>Note that the converse of the following lemma obviously doesn't hold in general\<close>
lemma dpll\<^sub>\<T>_final_state_is_dpll\<^sub>W_final_state: \<open>(\<forall>S'. \<not>(dpll\<^sub>\<T> S S')) \<Longrightarrow> \<forall>S'. \<not>(dpll\<^sub>W S S')\<close>
  using dpll\<^sub>W_step[of S] by auto

lemma dpll\<^sub>W_state\<^sub>\<T>_conclusive_is_dpll\<^sub>\<T>_conclusive:
  assumes inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> S)\<close> and
        concl: \<open>conclusive_dpll\<^sub>W_state (state\<^sub>\<T> S)\<close>
      shows \<open>conclusive_dpll\<^sub>\<T>_state S\<close>
  using assms(2) unfolding conclusive_dpll\<^sub>W_state_def 
proof (elim disjE)
  assume sat: \<open>trail (state\<^sub>\<T> S) \<Turnstile>asm clauses (state\<^sub>\<T> S)\<close>
  have cons: \<open>consistent_interp (lits_of_l (trail S))\<close>
    using inv by auto
  have \<open>lits_of_l (trail S) \<Turnstile>\<^sub>\<T> P\<close>
  proof (rule ccontr) \<comment> \<open>Trail needs to be \<T> consistent otherwise some theory lemma is falsified\<close>
    assume \<open>\<not> lits_of_l (trail S) \<Turnstile>\<^sub>\<T> P\<close>
    then obtain C where conflict: \<open>trail S \<Turnstile>as CNot C\<close> and 
                             ent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}\<close> and 
                          simple: \<open>C \<in> simple_clss (atm_of ` lits_of_l (trail S))\<close>
      using theory_conflict_trail[OF cons] by auto
    have \<open>C \<in># simple_clss_theory (clauses S)\<close>
      using simple_clss_trail_in_simple_clss_theory[OF inv ent] simple
      by (simp only: state\<^sub>\<T>_trail_equals_state simple_clss_theory_def
          atms_of_mm_state\<^sub>\<T>_clauses_equals)
    then have \<open>C \<in># clauses (state\<^sub>\<T> S)\<close> 
      by auto
    then have \<open>lits_of_l (trail S) \<Turnstile> C\<close>
      using sat by (simp add: true_annots_true_cls true_clss_def)
    then show \<open>False\<close>
      using conflict consistent_CNot_not[OF cons] by (simp add: true_annots_true_cls)
  qed
  then show ?thesis
    using sat by (simp add: conclusive_dpll\<^sub>\<T>_state_def)
next
  assume \<open>(\<forall>L\<in>set (trail (state\<^sub>\<T> S)). \<not> is_decided L) \<and> 
          (\<exists>C\<in>#clauses (state\<^sub>\<T> S). trail (state\<^sub>\<T> S) \<Turnstile>as CNot C)\<close>
  then show ?thesis
    by (simp add: conclusive_dpll\<^sub>\<T>_state_def)
qed

lemma dpll\<^sub>\<T>_no_more_step_is_a_conclusive_state:
  assumes final: \<open>(\<forall>S'. \<not>(dpll\<^sub>\<T> S S'))\<close> and
            inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> S)\<close>
          shows \<open>conclusive_dpll\<^sub>\<T>_state S\<close>
proof -
  have concl: \<open>conclusive_dpll\<^sub>W_state S\<close>
    using dpll\<^sub>\<T>_final_state_is_dpll\<^sub>W_final_state[OF final]
    by (rule dpll\<^sub>W_no_more_step_is_a_conclusive_state)
  show ?thesis
  proof (cases \<open>lits_of_l (trail S) \<Turnstile>\<^sub>\<T> P\<close>)
    case True \<comment> \<open>Follows immediately by definition\<close>
    then show ?thesis
      using concl by (auto simp: conclusive_dpll\<^sub>W_state_def conclusive_dpll\<^sub>\<T>_state_def)
  next
    case False
    have no_decisions: \<open>\<forall>L\<in>set (trail S). \<not> is_decided L\<close>
    proof (rule ccontr)
      assume \<open>\<not> (\<forall>L\<in>set (trail S). \<not> is_decided L)\<close>
      then obtain M' L M where split: \<open>backtrack_split (trail S) = (M', L # M)\<close>
        using backtrack_split_some_is_decided_then_snd_has_hd[of \<open>trail S\<close>] by auto
      have \<open>is_decided L\<close>
        using backtrack_split_snd_hd_decided[of \<open>trail S\<close>] split by auto
      then have \<open>dpll\<^sub>\<T> S (Propagated (- (lit_of L)) () # M, clauses S)\<close>
        by (rule backtrack\<^sub>\<T>[OF split _ False])
      then show False using final by auto \<comment> \<open>Having a decision contradicts finality of the state\<close>
    qed
    have cons: \<open>consistent_interp (lits_of_l (trail S))\<close>
      using inv by auto
    obtain C where conflict: \<open>trail S \<Turnstile>as CNot C\<close> and 
                        ent: \<open>P \<Turnstile>\<^sub>\<T>\<^sub>s {#C#}\<close> and 
                     simple: \<open>C \<in> simple_clss (atm_of ` lits_of_l (trail S))\<close>
      using theory_conflict_trail[OF cons False] by auto
    have \<open>C \<in># simple_clss_theory (clauses S)\<close>
      using simple_clss_trail_in_simple_clss_theory[OF inv ent] simple
      by (simp only: state\<^sub>\<T>_trail_equals_state simple_clss_theory_def
          atms_of_mm_state\<^sub>\<T>_clauses_equals)
    then have \<open>C \<in># clauses (state\<^sub>\<T> S)\<close> 
      by auto
    then show ?thesis
      using no_decisions conflict by (auto simp: conclusive_dpll\<^sub>\<T>_state_def)
  qed
qed

lemma dpll\<^sub>\<T>_conclusive_state_correct:
  assumes run: \<open>dpll\<^sub>\<T>\<^sup>*\<^sup>* ([], N) (M, N)\<close>
      and concl: \<open>conclusive_dpll\<^sub>\<T>_state (M, N)\<close>
  shows \<open>(M \<Turnstile>asm N \<and> lits_of_l M \<Turnstile>\<^sub>\<T> P) \<longleftrightarrow> satisfiable\<^sub>\<T> (set_mset N)\<close> (is \<open>?A \<longleftrightarrow> ?B\<close>)
proof -
  have inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (M, N))\<close>
    by (rule dpll\<^sub>\<T>_inv_rtranclp[OF run dpll\<^sub>W_all_inv_state\<^sub>\<T>_init])
  have cons: \<open>consistent_interp (lits_of_l M)\<close>
    using inv by auto
  have atms: \<open>atm_of ` lits_of_l M \<subseteq> atms_of_mm N\<close>
    using dpll\<^sub>W_all_inv_dest(2)[OF inv]
    by (simp only: state\<^sub>\<T>_trail_equals_state atms_of_mm_state\<^sub>\<T>_clauses_equals
        fst_conv snd_conv)
  show ?thesis
  proof
    assume sat: \<open>?A\<close>
    then obtain J where check: \<open>J \<Turnstile>\<^sub>\<T> P\<close> and 
                      extends: \<open>lits_of_l M \<subseteq> J\<close> and 
                        total: \<open>atm_of ` J = atms_of_mm N\<close> and 
                   consistent: \<open>consistent_interp J\<close>
      using theory_extendable[OF cons atms sat[THEN conjunct2]] by auto
    have \<open>J \<Turnstile>s set_mset N\<close>
      by (rule true_clss_mono_left[OF _ extends])
        (use sat in \<open>auto simp: true_annots_true_cls\<close>)
    then show \<open>?B\<close>
      using check total consistent by (auto simp: satisfiable\<^sub>\<T>_def)
  next
    assume sat: \<open>?B\<close>
    show \<open>?A\<close>
    proof (rule ccontr)
      assume \<open>\<not> ?A\<close>
      then obtain C where no_decisions: \<open>\<forall>L\<in>set M. \<not> is_decided L\<close> and 
                                member: \<open>C \<in># N + simple_clss_theory N\<close> and 
                              conflict: \<open>M \<Turnstile>as CNot C\<close>
        using concl by (auto simp: conclusive_dpll\<^sub>\<T>_state_def)
      have \<open>unsatisfiable (set_mset (N + simple_clss_theory N))\<close>
        using only_propagated_vars_unsat[OF no_decisions member conflict]
          dpll\<^sub>W_all_inv_dest(1,2)[OF inv] by auto
      then show False
        using unsatisfiable_with_lemmas_unsatisfiable\<^sub>\<T> sat by auto
    qed
  qed
qed

subsection \<open>Soundness\<close>
text 
\<open>
  The proof reuses the propositional development. Every \<^term>\<open>dpll\<^sub>\<T>\<close> step under the invariant
  corresponds to a \<^term>\<open>dpll\<^sub>W\<close> step inside the extended state, so the invariants of \<^term>\<open>dpll\<^sub>W\<close> 
  carry over, and the theory comes into play in most simulation lemmas and when we show that a final 
  state is conclusive. The conclusive state then (by the correctness lemma) allows us to conclude 
  soundness immediately.
\<close>
theorem dpll\<^sub>\<T>_sound:
  assumes run\<^sub>\<T>: \<open>dpll\<^sub>\<T> \<^sup>*\<^sup>* ([], N) (M, N)\<close>
      and final: \<open>\<forall>S. \<not> dpll\<^sub>\<T> (M, N) S\<close>
  shows \<open>(M \<Turnstile>asm N \<and> lits_of_l M \<Turnstile>\<^sub>\<T> P) \<longleftrightarrow> satisfiable\<^sub>\<T> (set_mset N)\<close>
proof -
  have run\<^sub>W: \<open>dpll\<^sub>W\<^sup>*\<^sup>* (state\<^sub>\<T> ([], N)) (state\<^sub>\<T> (M, N))\<close>
    using dpll\<^sub>W_all_inv_state\<^sub>\<T>_init dpll\<^sub>\<T>_star_is_dpll\<^sub>W_star run\<^sub>\<T> by auto
  then have inv: \<open>dpll\<^sub>W_all_inv (state\<^sub>\<T> (M, N))\<close>
    using dpll\<^sub>W_all_inv_state\<^sub>\<T>_init[of N] rtranclp_dpll\<^sub>W_all_inv by auto
  then have \<open>conclusive_dpll\<^sub>\<T>_state (M, N)\<close>
    by (rule dpll\<^sub>\<T>_no_more_step_is_a_conclusive_state[OF final])
  then show ?thesis
    by (rule dpll\<^sub>\<T>_conclusive_state_correct[OF run\<^sub>\<T>])
qed

end

end