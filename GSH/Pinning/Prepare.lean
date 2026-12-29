module

public import GSH.Pinning.Calibration

@[expose] public section

/-!
All fields which can affect a late ordinary offset are available
before asking for a row or a remainder. The inner summary may
depend on the raw target digits and the inner part, but not on
the inner tag. On every other name first pin one legal guard
decomposition.
-/
set_option autoImplicit false
namespace GSH.Pinning.Assembly
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    (B : Assembly P A k)

def Ready (t : B.T) (r : Role n) (j : P.J) (b : P.B) (u : Int) (w : P.C) (v : Int) :=
  B.typeOf t=r ∧ B.proj t=j ∧ (B.recd t).parameter=b ∧
  B.pre t=u%P.Φ ∧ (B.recd t).summary=w ∧ (r≠.inner → B.fixed t=v)

structure Draft (z : Int) (r : Role n) (j : P.J) (b : P.B) (u : Int) where
  summary : P.C
  value : Int
  good : Digit B.Q value
  provides : ∀ t, B.Ready t r j b u summary value → Covers (B.guard t) ((z/P.D)%B.Q)

theorem is_inner (t : B.T) : t.1=inner n ↔ B.typeOf t=.inner := by
  constructor
  · intro e
    unfold typeOf
    rw [e]
    rfl
  · intro h
    rw [←recover t.1 (B.G.hint t)]
    exact congrArg stage h

theorem prepare (z : Int) (r : Role n) (j : P.J) (b : P.B) (u : Int) :
    Nonempty (B.Draft z r j b u) := by
  let v := (z/P.D)%B.Q
  have ok : Digit B.Q v := Ordinary.rem (P.seed.qp B.first) _
  have valid := target_ok P.fp B.pos v
  by_cases e : r=.inner
  · subst r
    obtain ⟨w,live⟩ := P.policy.complete B.first j b _ valid
    refine ⟨⟨w,0,⟨Int.le_refl _,P.seed.qp B.first⟩,?_⟩⟩
    rintro t ⟨a,h,d,u0,s,_⟩
    have i := (B.is_inner t).mpr a
    rw [guard,ite_eq_left i,below]
    apply guardCover _ _ _ ok
    rw [protection,dite_eq_left i,h,d,s]
    exact live _
  · let A := P.policy.ordinary B.first r j b
    let X := guarded A P.fp B.pos (u%P.Φ)
    have full : Covers X v := guardCover _ _ _ ok (P.policy.rich _ _ _ _ _ valid)
    obtain ⟨g,h,lo,hi,sum⟩ := full
    have dg : Digit B.Q g := (guardLeft lo).1
    refine ⟨⟨P.policy.dummy,g,dg,?_⟩⟩
    rintro t ⟨a,k,l,d,_,p⟩
    have i : t.1≠inner n := fun h => e (a.symm.trans ((B.is_inner t).mp h))
    have eq : B.below t=X := by
      rw [below,protection,dite_eq_right i,a,k,l,d]
    rw [guard,ite_eq_right i,eq,p e]
    exact ⟨g,h,⟨lo,rfl⟩,hi,sum⟩

namespace Draft
variable {B} {z : Int} {r : Role n} {j : P.J} {b : P.B} {u : Int}
    (D : B.Draft z r j b u)

noncomputable def guardSlot : Config.slice (P.seed.orderAt (stage r) (past B.G.part (stage r))) :=
  if h : 0<(stage r).val then
    Config.ofDigit (x:=D.value)
      (q:=P.seed.orderAt (stage r) (past B.G.part (stage r))) (by
        rw [P.seed.known _ _ h]
        exact D.good)
  else Config.ofDigit (x:=0) ⟨Int.le_refl _,P.seed.orderPos _ _⟩

noncomputable def data : P.demand k (stage r) (past B.G.part (stage r)) :=
  (D.guardSlot,Config.ofDigit (Ordinary.rem (P.modulus_pos k _ _) z))

theorem data_eq (e : r≠.inner) : (D.data.1.val:Int)=D.value := by
  have p : 0<(stage r).val := by
    cases r with
    | inner => contradiction
    | ordinary q => cases q with | mk q l => cases l <;> simp [stage,early,late]
    | _ => simp [stage,outer,positive]
  rw [data,guardSlot,dite_eq_left p,Config.ofDigit_val]

def form (e : E) (plan : P.Y.Plan P.d) (tail : Bool) (spare : Fin (P.K+1)) : P.Form :=
  ⟨e,plan,tail,P.residue u,b,D.summary,spare⟩

end Draft
end GSH.Pinning.Assembly

