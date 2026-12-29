module

public import GSH.Mixed.Geom.SoftShift
public import GSH.Relocation.Link

@[expose] public section

/-! A two-sided interval around a winning physical flight.
The margin on the left supplies the clock cost after a previous hard,
the one on the right survives shortening at the next hard. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}


theorem past_power (power : PowerBound R t a b) (past : SamePast t u b) :
    PowerBound R u a b := by
  obtain ⟨x,y,z,rfl,rfl,hi⟩ := past
  rintro i j lo endAt room ⟨q,f,pos,small,per,eq⟩
  refine power i j lo endAt room ⟨q,f,pos,small,per,?_⟩
  intro n left right
  have p := eq n left right
  unfold High.line at *
  rw [letters_append,List.getElem?_append_left (by omega)] at p ⊢
  exact p

structure Broad (H : Almanac T R s C L (Record D M V b₀ Aux))
    (P : Incidence.Program A M V D b₀ Aux g.d) (i j : Nat) : Prop where
  valid : WellFormed L P
  live : i<H.stop P
  site : (H.line P).site i
  early : Trial.reach g≤i
  order : i≤j
  span : j+Trial.reach g≤headAt P
  soft : SoftZone L P (i-Trial.reach g) (j+Trial.reach g)
  back : PowerBound R P (i-Trial.reach g) i
  front : PowerBound R P j (j+Trial.reach g)

namespace Broad
variable (h : Broad H P i j)
include h

theorem revise (ok : WellFormed L Q) (past : SamePast P Q (j+Trial.reach g))
    (fin : H.Final) : Broad H Q i j := by
  have p := past.shorter (Nat.le_trans h.order (Nat.le_add_right _ _))
  have site := H.same_site h.valid ok p h.site
  exact ⟨ok,fin.available ok p.lengths.2 site,site,h.early,h.order,past.lengths.2,
    h.soft.from_past past,past_power h.back p,past_power h.front past⟩

theorem costLeft (room : inwardSpace s g C fore)
    (base : n+Trial.reach g≤i) :
    (H.line P).clock s.δ n+fore*s.δ≤(H.line P).clock s.δ i := by
  have charge := PowerBound.paid (A:=H.actual P h.valid) h.back
    (Nat.le_refl _) (Nat.le_of_lt h.live)
    (cost:=fore) (by unfold inwardSpace at room;omega)
  have low := (H.line P).ordered s.δ (show n≤i-Trial.reach g by omega)
  exact Nat.le_trans (Nat.add_le_add_right low _) (Nat.le_of_lt charge)

end Broad
end
end GSH.Relocation

