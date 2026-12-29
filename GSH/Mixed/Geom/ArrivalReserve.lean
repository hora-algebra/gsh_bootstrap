module

public import GSH.Mixed.Geom.ArrivalDue

@[expose] public section

/-! Moving from an eligible high origin on the original tape to
the actual high-to-V payment through that same starting history. -/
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

variable {E I : Type} {K : Dispatch.Service T p}
    {P₀ : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P₀} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {w₀ : Journal A M (Record D M V b₀ Aux) g.d}
    {f₀ : Frame A M (Record D M V b₀ Aux) g.d}
    {t₀ u₀ v₀ : Incidence.Program A M V D b₀ Aux g.d}


theorem Base.reserve (base : Base L P Q i) (broad : Broad H (P++Q) i j)
    (same : (H.line (P++Q)).Exposed (H.line W) i) (room : inwardSpace s g C fore) :
    (H.line W).clock s.δ (headAt P)+fore*s.δ≤(H.line W).clock s.δ i := by
  rw [←same.clock broad.site base.early,←same.clock broad.site (Nat.le_refl _)]
  exact broad.costLeft room (base.west broad)

structure ShortV (H : Almanac T R s C L (Record D M V b₀ Aux))
    (P Q W : Incidence.Program A M V D b₀ Aux g.d)
    (i : Nat) (a : PortRef A M V D b₀ Aux g.d) : Prop where
  text : W=P++Q
  base : Base L P Q i
  arrival : ArrivalV H W i a
  margin : (H.line W).clock s.δ (headAt P)+400*s.δ≤(H.line W).clock s.δ i

theorem ArrivalV.prepare (e : ArrivalV H W i a₀) (base : Base L P Q i) (start : Origin L P)
    (broad : Broad H X i j) (past : X=P++Q)
    (smooth : Smooth R.letter X W i)
    (same : (H.line X).Exposed (H.line W) i)
    (room : inwardSpace s g C 400) :
    ∃ V₀, ShortV H P V₀ W i a₀ := by
  subst X
  obtain ⟨V₀,eq,next⟩ := base.change broad start e.valid smooth
  exact ⟨V₀,eq,next,e,base.reserve broad same room⟩

namespace ShortV
variable (h : ShortV H P Q W i a₀)
include h

theorem nonempty : (cutSeal Q).1≠[] := by
  obtain ⟨rfl,base,e,_⟩ := h
  exact e.nonempty base

theorem smooth (past : Smooth R.letter (P++X) W i)
    (old : Base L P X i) (broad : Broad H (P++X) i j) (place : i+headAt Z=i'+headAt P) :
    Smooth R.letter (Z++(cutSeal X).1) (Z++(cutSeal Q).1) i' := by
  rw [h.text] at past
  exact old.shift broad past place

theorem due (reg : Pilot.Registry I num S.F.N) (ready : Geom.West.Ready S s step)
    (fin : H.Final)
    (later : Late H (P++(cutSeal Q).1) (Z++(cutSeal Q).1) (headAt P) (headAt Z))
    (pos : i+headAt Z=i'+headAt P) :
    ∃ c, ReceiptV H S reg step W (Z++(cutSeal Q).1) i i' (headAt P) (headAt Z) a₀ c := by
  obtain ⟨rfl,base,e,margin⟩ := h
  exact e.translated base reg ready fin later margin pos

end ShortV
end
end GSH.Relocation

