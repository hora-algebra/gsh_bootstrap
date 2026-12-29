module

public import GSH.Scaled.Answer

@[expose] public section

/-!
Any cap length divisible by the physical upper edge of the
module has a fixed quotient on all matching left witnesses.
This argument also supplies the final coarse tile quotient.
-/
set_option autoImplicit false
namespace GSH.Scaled
open FineSignal Coarse Multiple Stages Ordinary
variable {L H : Type} {m d s f c : Nat} {r δ : Int}
    {E : Fin s → Type} {U : Demand s} {G : Dispatch E U δ f c}
    {S : FineSignal.Scale L H m r} {P : Coupling G S d}

theorem quotient {t : P.T} {a g b h a' g' : Int}
    (l : P.A.L t g a) (l' : P.A.L t g' a') (v : P.A.R t h b) :
    (a+b)/P.A.W.top t.1=(a'+b)/P.A.W.top t.1 := by
  obtain ⟨l0,x,l,rfl⟩ := l
  obtain ⟨l1,w,l',rfl⟩ := l'
  obtain ⟨v0,_,z,y,_,m',r',_,eq,hit⟩ := v
  have one := Place.change l m' r' l0 v0 eq hit
  have two := Place.change l' m' r' l1 v0 eq hit
  exact one.2.trans two.2.symm

variable {x x' y : P.Arm} {q : Int}

theorem fixed_q (u : P.left x) (u' : P.left x') (v : P.right y)
    (e : P.Together x y) (e' : P.Together x' y) (pos : 0<q)
    (div : P.D*P.A.W.top x.t.1∣q) :
    (P.physical x+P.physical y)/q=(P.physical x'+P.physical y)/q := by
  have hx : P.A.L x.t x'.g x'.a := (e'.1.trans e.1.symm) ▸ u'.1
  have hy : P.A.R x.t y.g y.a := e.1.symm ▸ v.1
  apply upper (Int.mul_pos P.dp (P.A.W.top_pos _)) pos div
  rw [←Int.ediv_ediv_of_nonneg (Int.le_of_lt P.dp),←Int.ediv_ediv_of_nonneg (Int.le_of_lt P.dp),
    (Coupling.legal u v e).2.1,(Coupling.legal u' v e').2.1]
  exact quotient (P:=P) u.1 hx hy

theorem fixed_cap (u : P.left x) (u' : P.left x') (v : P.right y)
    (e : P.Together x y) (e' : P.Together x' y) (pos : 0<q)
    (div : P.D*P.A.W.top x.t.1∣q) :
    (P.physical x+P.physical y)%q-P.physical x=
    (P.physical x'+P.physical y)%q-P.physical x' :=
  right_cap (fixed_q u u' v e e' pos div)

end GSH.Scaled

