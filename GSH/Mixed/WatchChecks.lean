module

public import GSH.Mixed.WatchSmooth

@[expose] public section

/-! Check a conservative issue directly on the finite episode. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {Θ η cut₀ key key₁ x₀ y₀ i₀ rank length₀ : Nat}
namespace Dossier

theorem survives {K Y W : Type} (B : Booklet p K Y W) (A : FrameTimes) (U : Beacon.Tables p)
    (now : (B.notice key).present) (ordinary : (B.request key).terminal=false)
    (prior : ∀ m, (B.notice m).present → ¬B.PastRefusal A U key m)
    (weak : B.kind key=.slot → (B.notice key).weak)
    (absent : ∀ m, (B.notice m).present → ¬B.WeakRefusal A key m)
    (tests : ∀ m, (B.notice m).present → (B.notice key).last<m → B.clock m<cut₀ →
      ¬B.Hidden A key m → ¬B.expires key m ∧ B.sign U key m) :
    (B.episode A U).Survives key cut₀ := by
  refine ⟨⟨?_,fun slot _ => weak slot,?_⟩,ordinary,?_⟩
  · intro m e visible pred
    have z : (B.notice m).present := pred.1
    have l := issue_lt.mp e
    exact prior m z ⟨l,mt (B.hidden A U l).mpr visible,(B.value A U z now).mp pred⟩
  · intro m near stop
    exact absent m (B.nonempty _ (B.slot.mp near.2.1)) ⟨(B.close A U).mp near,stop⟩
  intro m e old visible
  have l := issue_lt.mp e
  rw [B.start] at old
  by_cases z : (B.notice m).present
  · exact (B.value A U now z).mpr (tests m z l old (mt (B.hidden A U l).mpr visible))
  exact ⟨now,fun q => (z q).elim⟩


end Dossier
end
end GSH.Mixed.Cold

