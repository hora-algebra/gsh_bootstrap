module

public import GSH.Bidding.Fields

@[expose] public section

/-! Tests on both arms work in local coordinates. The
geometric hypotheses give inclusion of every needed projection
in the tested set, with explicit origin translation. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
namespace Solicits
variable {S : Solicits p} {m : Nat}

def Old (S : Solicits p) (U : Tables p) (δ : Int) (t : Past p) :=
  ∃ s, S.L s ∧ RowsAt U δ s t

def New (S : Solicits p) (U : Tables p) (δ : Int) (t : Future p) :=
  ∃ s, S.R s ∧ ColumnsAt U δ s t

structure Before (S : Solicits p) (F : Almanac T R s C L (Record D M V b Aux))
    (δ : Int) (h m : Nat) (w : Journal A M (Record D M V b Aux) g.d)
    (a : PortRef A M V D b Aux g.d) : Prop where
  covers : ∀ t : PortRef A M V D b Aux g.d, t.Known L (Journal.erase w) →
    t.output<a.output → block (F.changed w) a.output≤block (F.changed w) t.output+m →
    ∃ s, S.W s ∧ WAt U δ s t.back
  visits : ∀ j, F.Prior h w a.output j → S.prior (j-δ)

structure After (S : Solicits p) (F : Almanac T R s C L (Record D M V b Aux))
    (δ : Int) (h m : Nat) (w : Journal A M (Record D M V b Aux) g.d)
    (c : PortRef A M V D b Aux g.d) : Prop where
  covers : ∀ t : PortRef A M V D b Aux g.d, t.Known L (Journal.erase w) →
    c.output<t.output → block (F.changed w) t.output≤block (F.changed w) c.output+m →
    ∃ s, S.Z s ∧ EAt U δ s t.ahead
  anchors : ∀ j, F.Ambient h w c.output j → S.later (j-δ)

theorem fix (U : Tables p) (δ x : Int) : EqAt U δ (x-δ) x := rfl

theorem Before.supplies (seen : S.Before F δ h m w a)
    (ok : Almanac.permitted L w) (opening : a.kind.left)
    (y : S.Wants (a.left-δ) a.saved.left) :
    F.OpenOK h w a := by
  apply Almanac.direct_start ok opening
  intro j t
  have p := y.sees _ (seen.visits _ t)
  rwa [show a.left-δ-(j-δ)=a.left-j by omega] at p

theorem After.supplies (seen : S.After F δ h m w c)
    (ok : Almanac.permitted L w) (finish : c.kind.right)
    (y : S.Gives (c.right-δ) c.saved.right) :
    F.EndOK (B:=B) Z h w c := by
  apply Almanac.direct_finish Z ok finish
  intro j t
  have p := y.sees _ (seen.anchors _ t)
  rwa [show j-δ-(c.right-δ)=j-c.right by omega] at p

theorem low_left {t : Past p} (opening : a.kind.left)
    (y : S.Wants (a.left-δ) a.saved.left) (old : S.Old U δ t) :
    ¬Beacon.Signed U t a.column := by
  obtain ⟨f,g,k⟩ := old
  rw [PortRef.column,Record.column,ite_eq_left opening]
  exact fun h => y.ordinary _ g ((same_signed k ((fix U δ a.left).column _)).mpr h)

theorem low_right {t : Future p} (finish : c.kind.right)
    (y : S.Gives (c.right-δ) c.saved.right) (later : S.New U δ t) :
    Beacon.Signed U c.row t := by
  obtain ⟨f,g,k⟩ := later
  rw [PortRef.row,Record.row,ite_eq_left finish]
  exact (same_signed ((fix U δ c.right).row _) k).mp (y.ordinary _ g)

end Solicits
end
end GSH.Bidding
