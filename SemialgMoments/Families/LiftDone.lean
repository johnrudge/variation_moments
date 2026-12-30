module

public import SemialgMoments.Families.LiftAssemble
public import SemialgMoments.Families.LiftFinal

/-!
# Lemma lift, unconditionally

**`LiftLit.statement`**: the manuscript's Lemma lift (`LiftLit.Statement`), with no hypotheses.
Step 5a (local Artin–Mazur) is `LiftFun.hyp5aP_all` (Families/LiftFinal): at each evaluation
point, `A` is étale over `ℚ̄[x]`, proved through the Taylor map `A → ℂ⟦Z⟧`, the trace dual of the
integral closure (KEY, CoreKey), the splitting idempotent (CoreIdem/CoreFlat/CoreDer) and
faithfully flat descent (FlatDesc, LiftMid2).
-/

@[expose] public section

namespace SemialgMoments.ArithVar.VarN.LiftLit

/-- **Lemma lift** (variation.tex), as stated. -/
theorem statement : Statement :=
  statement_of_hyp5a (fun p => SemialgMoments.Families.LiftFun.hyp5aP_all p)

end SemialgMoments.ArithVar.VarN.LiftLit

end
