module

public import GSH.Mixed.Geom.HorizonVisits
public import GSH.Mixed.RearLow

@[expose] public section

/-! Opening reports at later low slots and transfer of the
west-facing comparisons. Those comparisons can include ports
strictly preceding the high visit. -/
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


namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')
include h

theorem open_report (pos : q<a.output) (pos' : q'<a'.output)
    (e : a.Shift a' r r')
    (far : block (F.changed w) q + E.times.near<block (F.changed w) a.output)
    (ok : F.OpenOK E.times.near w a) : F.OpenOK E.times.near v a' := by
  have eq : a.output+j'=a'.output+j := by have := h.align;have := e.output;omega
  have far' : block (F.changed v) q' + E.times.near<block (F.changed v) a'.output := by
    have := h.offset pos pos' eq
    omega
  have west (u : D₀.W.Raw) : F.UsesWest E.times.near a.origin u w a.output →
      F.UsesWest E.times.near a'.origin u v a'.output := by
    intro f i k
    obtain ⟨i',d,p⟩ := h.symm.claim pos eq.symm far' k
    rw [e.origin_shift,show a.origin+((r':Int)-r)-i=a.origin-i' by have := h.align;omega]
    exact f _ p
  refine ⟨h.new.ok,?_⟩
  have v₀ := ok.2
  have d : a'.west=a.west := by rw [PortRef.west,PortRef.west,e.kind,e.saved]
  rw [d,←e.saved]
  cases t : a.west with
  | some y => rw [t] at v₀;exact west y v₀
  | none =>
    rw [t] at v₀
    obtain ⟨l,t,⟨i,p,r₀⟩,s⟩ := v₀
    obtain ⟨i',d₀,k⟩ := h.previous_visit pos' eq far p
    refine ⟨l,t,⟨i',k,?_⟩,west _ s⟩
    rw [e.origin_shift,show a.origin+((r':Int)-r)-i'=a.origin-i by have := h.align;omega]
    exact r₀

theorem previous_test (pos : q<a.output) (pos' : q'<a'.output)
    (eq : a.output+j'=a'.output+j)
    (goal : ItemAt U ((j':Int)-j) (a.item c).goal (a'.item c').goal)
    (yes : F.Previous E.radius w a c) : F.Previous E.radius v a' c' := by
  have bal := h.offset pos pos' eq
  have cur : EchoTable.west F E.radius w q a c (EchoTable.before F w q) := by
    apply (EchoTable.west_uses h.old.cap (Nat.le_of_lt pos)).mpr
    intro z known earlier near
    exact yes z known (Nat.lt_trans earlier pos) near
  have next : EchoTable.west F E.radius v q' a' c' (EchoTable.before F v q') := by
    intro k due
    rw [←h.west,←goal.name h.phase]
    exact cur k (by omega)
  intro z' known lt near
  rcases Nat.lt_or_ge z'.output q' with before|after
  · exact (EchoTable.west_uses h.new.cap (Nat.le_of_lt pos')).mp next _ known before near
  obtain ⟨z,k,m,late⟩ := h.symm.translate known after
  have g := m.symm.output
  have := h.offset late (h.symm.strict known after) g
  exact (goal.past m.symm.back).mp (yes _ k (by omega) (by omega))

theorem following_test (pos : r≤c.output)
    (old : a.Own c L (erase w)) (new : a'.Own c' L (erase v))
    (e : a.Shift a' r r') (f : c.Shift c' r r')
    (yes : F.Following E.radius w a c) : F.Following E.radius v a' c' := by
  intro z' k lt near
  have low : r'<z'.output := by have := f.output;omega
  obtain ⟨z,u,g⟩ := h.part.symm.known k (Nat.le_of_lt low)
  have high : r≤z.output := by have := g.output;omega
  have := h.part.offset pos high f.output g.output.symm
  apply ((e.goal f old new F.length_pos).tests g.symm.same.future).mp
  exact yes _ u (by have := f.output;have := g.output;omega) (by omega)

end Horizon
end
end GSH.Mixed.Cold

