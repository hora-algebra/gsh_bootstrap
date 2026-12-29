module

public import GSH.Mixed.Echo

@[expose] public section

/-!
Split the weak comparisons of a low opening at a later visit.
The continuation supplies only the answer table, queried at a
relative name and a remaining lifetime. All comparisons strictly
earlier than the opening have already been decided.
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


namespace EchoTable

def west (F : Almanac T R s C L (Record D₀ M V b Aux)) (m : Nat)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat)
    (a c : PortRef α M V D₀ b Aux g.d) (σ : Echo U) :=
  ∀ k : Tick p, k.val+block (F.changed w) a.output=block (F.changed w) i+m →
    σ k (U.name i (a.item c).goal)

def east (F : Almanac T R s C L (Record D₀ M V b Aux)) (m : Nat)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat)
    (a c : PortRef α M V D₀ b Aux g.d) (σ : Echo U) :=
  ∀ k : Tick p, k.val+block (F.changed w) i=block (F.changed w) c.output+m →
    σ k (U.name i (a.item c).goal)

def reserved (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (i : Nat)
    (a c : PortRef α M V D₀ b Aux g.d) (σ : Echo U) :=
  E.pilot.eligible w a.output ∧ F.Previous E.radius w a c ∧
    (∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → z.output<i → c.output<z.output →
      block (F.changed w) z.output≤block (F.changed w) c.output+E.radius →
      U.tests (a.item c).goal z.ahead) ∧ east F E.radius w i a c σ

theorem west_uses (cap : m≤capacity p) (pos : i≤a.output) :
    west F m w i a c (before F w i) ↔
    ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → z.output<i →
      block (F.changed w) a.output≤block (F.changed w) z.output+m →
        U.past (a.item c).goal z.back := by
  have d : block (F.changed w) i≤block (F.changed w) a.output :=
    (F.changed w).label_mono pos
  constructor
  · intro h z kn lt near
    have le : block (F.changed w) z.output≤block (F.changed w) i :=
      (F.changed w).label_mono (Nat.le_of_lt lt)
    let k : Tick p := ⟨block (F.changed w) i+m-block (F.changed w) a.output,by omega⟩
    apply (read_before F w i k (a.item c).goal).mp (h k ?_) z kn lt <;>
      dsimp only [k] <;> omega
  intro h k eq
  exact (read_before ..).mpr fun z kn lt near => h z kn lt (by omega)

theorem east_uses (cap : m≤capacity p) (pos : c.output<i) :
    east F m w i a c (after F w i) ↔
    ∀ z : PortRef α M V D₀ b Aux g.d, z.Known L (erase w) → i≤z.output →
      block (F.changed w) z.output≤block (F.changed w) c.output+m →
        U.tests (a.item c).goal z.ahead := by
  have d : block (F.changed w) c.output≤block (F.changed w) i :=
    (F.changed w).label_mono (Nat.le_of_lt pos)
  constructor
  · intro h z kn lt near
    have le : block (F.changed w) i≤block (F.changed w) z.output :=
      (F.changed w).label_mono lt
    let k : Tick p := ⟨block (F.changed w) c.output+m-block (F.changed w) i,by omega⟩
    apply (read_after F w i k (a.item c).goal).mp (h k ?_) z kn lt <;>
      dsimp only [k] <;> omega
  intro h k eq
  exact (read_after ..).mpr fun z kn lt near => h z kn lt (by omega)

theorem qualify (ok : Almanac.permitted L w) (own : a.Own c L (erase w))
    (cap : E.radius≤capacity p) (early : c.output<i)
    (room : block (F.changed w) i+2*E.radius≤block (F.changed w) (headAt w)) :
    E.pilot.Qualified E.radius w a.output ↔ reserved E w i a c (after F w i) := by
  rw [E.pilot.actual _ ok own]
  unfold Pilots.TrueAt reserved
  rw [east_uses cap early]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨h,_⟩
    exact ⟨fun z kn _ => h z kn,fun z kn lt => h z kn (by omega)⟩
  rintro ⟨l,r⟩
  have le : block (F.changed w) c.output≤block (F.changed w) i :=
    (F.changed w).label_mono (Nat.le_of_lt early)
  refine ⟨?_,by omega⟩
  intro z kn hi lo
  rcases Nat.lt_or_ge z.output i with e|e
  · exact l _ kn e hi lo
  · exact r _ kn e lo

end EchoTable
end
end GSH.Mixed.Cold
