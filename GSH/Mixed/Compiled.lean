module

public import GSH.Mixed.Consistent

@[expose] public section

/-!
Simultaneous chronology and finite compilation of actual
marked requests. No candidate at an unmatched terminal is
assumed to extend to another continuation.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Almanac Hot
variable {K Y J : Type} {E : Ledger F}

namespace Edition
variable {u t x y z' : Incidence.Program α M V D₀ b Aux g.d}
    {l : Y} {d₀ : Bid p M V} {r₀ : Hot.Entry p.L K Y}
    {W : Edition E K Y J}


theorem synchronized (h : W.Sound) : W.agenda.Synchronized L := by
  intro u x y z r₀ c A B i g₀
  obtain ⟨_,v⟩ := ordinary c g₀
  have e := shared h c g₀
  refine ⟨v.notice e,?_,?_,?_,?_,?_⟩
  · intro j
    constructor
    · intro q
      obtain ⟨_,a⟩ := ordinary c q
      exact a.next h e q c.clear
    intro q
    obtain ⟨_,a⟩ := ordinary c.symm q
    exact a.next h e.symm q c.clear
  · intro j q
    obtain ⟨_,a⟩ := ordinary c q
    exact ⟨a.mature,(a.moved h e).mature⟩
  · intro j q
    obtain ⟨_,a⟩ := ordinary c q
    have r := congrArg Request.general (a.same h e)
    exact r
  · intro j q
    obtain ⟨_,a⟩ := ordinary c q
    have r := congrArg Request.order (a.same h e)
    change Pay.Offer.Same p.L _ _ (W.send _ _ j).order (W.send _ _ j).order
    rw [r]
    exact ⟨fun _ _ => rfl,rfl,rfl,fun _ _ => rfl⟩
  · intro j q
    obtain ⟨_,a⟩ := ordinary c q
    have r := congrArg Request.correction (a.same h e)
    exact r

theorem verified (h : W.Sound)
    (hv : Listed V) (hk : Listed K) (hy : Listed Y) (hj : Listed J) :
    W.agenda.Ready L :=
  ⟨F.ha,F.hm,hv,F.hd,hk,hy,hj,W.cold h,synchronized h⟩

theorem finite_clock (h : W.Sound)
    (hv : Listed V) (hk : Listed K) (hy : Listed Y) (hj : Listed J)
    (τ reserve n : Nat) (pos : 0<reserve) :
    ∃ C : W.agenda.Clock L τ reserve, n<C.budget.m :=
  W.agenda.clocks (verified h hv hk hy hj) τ pos n

end Edition
end
end GSH.Mixed.Cold
