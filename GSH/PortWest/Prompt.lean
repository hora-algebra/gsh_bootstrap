module

public import GSH.PortWest.Cost

@[expose] public section

/-! Independence of a completed high report under a change of all
syntax after a (possibly unresolved) later header. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortPack

open GSH.Beacon
variable {w' : Journal A M (Record D M V b Aux) g.d}


def Causal (E : Ledger F) :=
  ∀ {t v : Incidence.Program A M V D b Aux g.d} {j q : Nat},
    WellFormed L t → WellFormed L v →
    Smooth R.letter t v q → Alive (F.line t) q →
    Alive (F.line t) j → (F.line t).next j≤q →
    E.voice.row v j=E.voice.row t j

theorem causal {H Y : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config Y K.n K.τ}
    {S : Dispatch.Station K P}
    {B : Board K H (Record D M V b Aux) g.d}
    (fin : F.Final) (pr : F.SmoothPrompt S B)
    (issued : E.voice=F.voices U pr.prompt) :
    Causal E := by
  intro t v j q ok other smooth live earlier done
  have see := fin.smooth ok other smooth live
  have same : (F.line t).next j=(F.line v).next j :=
    (see.next (i:=j) (.inl rfl)).eq done
  have eq : F.steady S B t j=F.steady S B v j ∧
      F.anchor S B t j=F.anchor S B v j := by
    by_cases ample : j+S.widthAt≤(F.line t).next j
    · have c : F.SmoothCommon S t v j :=
        ⟨⟨ok,earlier,ample,Nat.lt_of_le_of_lt done live.1,rfl⟩,
          other,smooth.shorter done,Nat.lt_of_le_of_lt done see.other⟩
      exact ⟨c.same_steady pr,c.same_anchor pr⟩
    have no₁ : ¬ F.highOK S t j := fun e => ample e.2.2.1
    rw [same] at ample
    have no₂ : ¬ F.highOK S v j := fun e => ample e.2.2.1
    simp only [Almanac.steady,Almanac.highData,Almanac.anchor,
      Almanac.okHigh,no₁,no₂,false_and,ite_false,and_self]
  rw [issued]
  simp only [Almanac.voices,Almanac.highRowAt,eq.1,eq.2]

end PortPack

end
end GSH.Mixed.Cold

