module

public import GSH.Physical.Frame

@[expose] public section

/-!
Additional information available to the right on the extra
families. Each assertion quantifies over every arithmetic
competitor. There are no letter or suffix hypotheses.
-/
set_option autoImplicit false
namespace GSH.Physical
variable {A E : Type} {n k : Nat} {τ : Int}

structure ExtraCaps (F : Frame A E n τ k) (Q : Int) : Prop where
  inner : ∀ {t x x'}, F.L t x → F.L t x' → (F.info t).1=.inner →
    ∀ {q : Int}, 0<q → q≤Q → x%(q*τ)=x'%(q*τ)
  exact : ∀ {t x x'}, F.L t x → F.L t x' →
    ((F.info t).1=.outer ∨ (F.info t).1=.positive) →
    x%(F.lev n).L=x'%(F.lev n).L

namespace ExtraCaps
variable {F : Frame A E n τ k} {Q q x x' : Int} {t : F.Tag}
theorem phase (H : ExtraCaps F Q) (l : F.L t x) (l' : F.L t x')
    (e : (F.info t).1=.inner) (qp : 0<q) (sm : q≤Q) (y : Int) :
    (x+y)%(q*τ)=(x'+y)%(q*τ) := by
  rw [Int.add_emod,Int.add_emod x',H.inner l l' e qp sm]

theorem cap (H : ExtraCaps F Q) (l : F.L t x) (l' : F.L t x')
    (e : (F.info t).1=.outer ∨ (F.info t).1=.positive) (y : Int) :
    (x+y)%(F.lev n).L=(x'+y)%(F.lev n).L := by
  rw [Int.add_emod,Int.add_emod x',H.exact l l' e]

end ExtraCaps
end GSH.Physical

