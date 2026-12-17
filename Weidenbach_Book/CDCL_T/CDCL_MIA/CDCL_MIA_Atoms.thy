theory CDCL_MIA_Atoms
  imports CDCL_T.Theory_Intf MIA_Tactic.MIA_Formula_Solver
begin

section \<open>MIA Atoms\<close>
text 
\<open>
  I use my own atom type. Later on we would like to have a mapping from nat/int <=> 'b mia_atom,
  simply because it is more efficient and more compatible with IsaSAT. A MIA atom is either a 
  propositional variable or a mixed arithmetic constraint.
\<close>
datatype 'b mia_atom = ArithAtom \<open>constraint\<close> | BoolAtom 'b

definition lit_of_arith_atom :: \<open>bool \<Rightarrow> constraint \<Rightarrow> 'b mia_atom literal\<close> where
  \<open>lit_of_arith_atom b c = (case b of False \<Rightarrow> Neg (ArithAtom c) | True \<Rightarrow> Pos (ArithAtom c))\<close>

lemma lit_of_arith_atom_simps[simp]:
  \<open>lit_of_arith_atom False c = Neg (ArithAtom c)\<close>
  \<open>lit_of_arith_atom True c = Pos (ArithAtom c)\<close>
  by (auto simp: lit_of_arith_atom_def)

lemma atm_of_arith_atom[simp]: \<open>atm_of (lit_of_arith_atom b c) = (ArithAtom c)\<close>
  by (cases b; auto)

definition lit_of_bool_atom :: \<open>bool \<Rightarrow> 'b \<Rightarrow> 'b mia_atom literal\<close> where
  \<open>lit_of_bool_atom b x = (case b of False \<Rightarrow> Neg (BoolAtom x) | True \<Rightarrow> Pos (BoolAtom x))\<close>

lemma lit_of_bool_atom_simps[simp]:
  \<open>lit_of_bool_atom False x = Neg (BoolAtom x)\<close>
  \<open>lit_of_bool_atom True x = Pos (BoolAtom x)\<close>
  by (auto simp: lit_of_bool_atom_def)

lemma atm_of_bool_atom[simp]: \<open>atm_of (lit_of_bool_atom b x) = (BoolAtom x)\<close>
  by (cases b; auto)

definition holds_atm :: \<open>real valuation \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> 'b mia_atom \<Rightarrow> bool\<close> where
  \<open>holds_atm v \<beta> = (\<lambda>a. case a of (ArithAtom c) \<Rightarrow> (v \<Turnstile>\<^sub>c c) | (BoolAtom x) \<Rightarrow> \<beta> x)\<close>

lemma holds_atm_simps[simp]:
  \<open>holds_atm v \<beta> (ArithAtom c) = (v \<Turnstile>\<^sub>c c)\<close>
  \<open>holds_atm v \<beta> (BoolAtom x)  = \<beta> x\<close>
  by (auto simp: holds_atm_def)

definition holds_lit :: \<open>real valuation \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> 'b mia_atom literal \<Rightarrow> bool\<close> where
  \<open>holds_lit v \<beta> = (\<lambda>L. case L of (Pos a) \<Rightarrow> (holds_atm v \<beta> a) | (Neg a) \<Rightarrow> (\<not> (holds_atm v \<beta> a)))\<close>

lemma holds_lit_simps[simp]:
  \<open>(holds_lit v \<beta> (Pos a)) = (holds_atm v \<beta> a)\<close>
  \<open>(holds_lit v \<beta> (Neg a)) = (\<not> (holds_atm v \<beta> a))\<close>
  by (auto simp: holds_lit_def)

lemma holds_lit_of_simps[simp]:
  \<open>(holds_lit v \<beta> (lit_of_arith_atom b c)) \<longleftrightarrow> (b \<longleftrightarrow> v \<Turnstile>\<^sub>c c)\<close>
  \<open>(holds_lit v \<beta> (lit_of_bool_atom b x)) \<longleftrightarrow> (b \<longleftrightarrow> \<beta> x)\<close>
  by (cases b; auto)+

lemma holds_lit_contradiction:
  assumes \<open>holds_lit v \<beta> L\<close> and \<open>holds_lit v \<beta> (-L)\<close>
  shows \<open>False\<close>
  using assms by (cases L; auto)

lemma holds_lit_neg_implies_uminus: 
  assumes \<open>\<not> holds_lit v \<beta> L\<close>
  shows \<open>holds_lit v \<beta> (-L)\<close>
  using assms by (cases L; auto)

lemma holds_lit_valid: \<open>holds_lit v \<beta> L \<or> holds_lit v \<beta> (- L)\<close>
  by (cases L) auto

definition lit_to_mf :: \<open>'b mia_atom literal \<Rightarrow> 'b mia_formula\<close> where
  \<open>lit_to_mf L = (case L of (Pos (ArithAtom c)) \<Rightarrow> Lit True c  | 
                            (Neg (ArithAtom c)) \<Rightarrow> Lit False c |
                            (Pos (BoolAtom b)) \<Rightarrow> BVar True b  |
                            (Neg (BoolAtom b)) \<Rightarrow> BVar False b)\<close>

lemma lit_to_mf_simps[simp]:
  \<open>lit_to_mf (Pos (ArithAtom c)) = Lit True c\<close>
  \<open>lit_to_mf (Neg (ArithAtom c)) = Lit False c\<close>
  \<open>lit_to_mf (Pos (BoolAtom b)) = BVar True b\<close>
  \<open>lit_to_mf (Neg (BoolAtom b)) = BVar False b\<close>
  by (auto simp: lit_to_mf_def)

lemma lit_to_mf_correct: \<open>holds_lit v \<beta> L \<longleftrightarrow> sat_mf_struct v \<beta> (lit_to_mf L)\<close>
  by (cases L; auto simp: lit_to_mf_def split: mia_atom.splits)

subsection \<open>Integral Constraint\<close>
text \<open>Since we require this constraint a lot for the mixed formulas, I will use an abbreviation
      so that we do not have to unfold definitions about it all the time, and also do not nest
      definitions too deeply.\<close>
abbreviation wf_integral :: \<open>(nat \<Rightarrow> real) \<Rightarrow> var set \<Rightarrow> bool\<close> where
  \<open>wf_integral v Is \<equiv> (\<forall>x \<in> Is. v x \<in> \<int>)\<close>

end
