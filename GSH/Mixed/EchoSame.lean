module

public import GSH.Mixed.EchoUses

@[expose] public section

/-!
At an earlier slot outside the protected band, every necessary
later pilot test and its morning marker is complete. At the
endpoint of a pilot range the next visit may equal the shared cut.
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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}


def Tuned (E : Ledger F) :=
  ∃ (B : GSH.Orbit.Lamp α) (Z : D₀.E.Coarse B.k),
    E.pilot=F.pilots (B:=B) Z E.times.near

namespace CommonSite
variable (h : CommonSite F r w v q)
include h

theorem old_table : EchoTable.before F w q=EchoTable.before F v q := by
  funext u j
  apply propext
  have forward : EqAt U 0 (q:Int) q := EqAt.zero.mpr rfl
  constructor
  · refine EchoTable.extend_before forward (F:=F) (v:=w) (w:=v) ?_ u j
    intro z kn lt
    exact ⟨_,kn.from_past h.same.symm lt,lt,by
      rw [h.same_block (Nat.le_of_lt lt),h.same_block (Nat.le_refl _)],
      EqAt.past (EqAt.zero.mpr rfl) _ _⟩
  · refine EchoTable.extend_before forward (F:=F) (v:=v) (w:=w) ?_ u j
    intro z kn lt
    exact ⟨_,kn.from_past h.same lt,lt,by
      rw [h.same_block (Nat.le_of_lt lt),h.same_block (Nat.le_refl _)],
      EqAt.past (EqAt.zero.mpr rfl) _ _⟩

theorem earlier_finish (large : 10≤m)
    (k : F.EndOK (B:=lamp) Z m w c)
    (room : block (F.changed w) c.output+m<block (F.changed w) q) :
    F.EndOK (B:=lamp) Z m v c := by
  refine ⟨h.second,?_⟩
  have g := k.2
  cases t : c.east with
  | some j =>
    rw [t] at g
    exact h.forecast g room
  | none =>
    rw [t] at g
    obtain ⟨z,l,p,u⟩ := g
    exact ⟨z,l,h.morning p (by omega),h.forecast u room⟩

theorem reservation (tuned : Tuned E) (large : 10≤E.times.near)
    (old : a.Own c L (erase w)) (new : a.Own c L (erase v))
    (room : block (F.changed w) c.output+E.times.near<block (F.changed w) q)
    (good : EchoTable.reserved E w q a c σ) :
    EchoTable.reserved E v q a c σ := by
  obtain ⟨pass,back,front,bid⟩ := good
  have late := is_after (w:=w) (F:=F) (i:=c.output) (q:=q) (by omega)
  have early := Nat.lt_of_le_of_lt old.order late
  refine ⟨?_,h.past_weak early back,?_,?_⟩
  · obtain ⟨B,Z,k⟩ := tuned
    rw [k] at pass ⊢
    obtain ⟨a₀,c₀⟩ := (F.reports (B:=B) Z _ old).mp pass
    exact (F.reports (B:=B) Z _ new).mpr
      ⟨h.opened a₀ (Nat.le_of_lt early),h.earlier_finish large c₀ room⟩
  · intro z kn lt gt close
    apply front z (kn.from_past h.same.symm lt) lt gt
    rw [h.same_block (Nat.le_of_lt lt),h.same_block (Nat.le_of_lt late)]
    exact close
  unfold EchoTable.east at bid
  rw [h.same_block (Nat.le_refl _),h.same_block (Nat.le_of_lt late)] at bid
  exact bid

end CommonSite

end
end GSH.Mixed.Cold
