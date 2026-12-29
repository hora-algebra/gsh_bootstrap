module

public import GSH.Mixed.WatchDetected

@[expose] public section

/-! Any near general success on an admissible continuation would
already have triggered the unilateral veto on the source spelling. -/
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

def FreeWindow (S : RegisterState α M V D₀ b Aux g.d)
    (J : Dispatching F) (E : Ledger F)
    (t : Incidence.Program α M V D₀ b Aux g.d) (q Θ : Nat) :=
  ∀ ⦃i j d⦄, S.Granted J E t i j d → d.plan.aim.general →
    block (F.changed (S.script t)) q≤E.beat S.past t j →
    E.beat S.past t j≤block (F.changed (S.script t)) q+Θ → False

theorem Granted.forecast (e : S.Granted J E t key x₀ d₀) (typed : Archive.Typed E)
    (gen : d₀.plan.aim.general) (arr : Arrived J E S t)
    (bounds : Reserves J) (span : Θ+(E.times.near+E.times.delay)≤p.L.k)
    (lower : block (F.changed (S.script t)) q≤E.beat S.past t x₀)
    (upper : E.beat S.past t x₀≤block (F.changed (S.script t)) q+Θ) (η : Nat) :
    ∃ role i j k o m a,
      Watch J E (S.script t) S.start S.first q role i j k
        (block (F.changed (S.script t)) q-η) o ∧
      o.plan.aim.target=.general m a ∧
      block (F.changed (S.script t)) k+m≤block (F.changed (S.script t)) q+Θ ∧
      block (F.changed (S.script t)) q≤block (F.changed (S.script t)) k+m+400 := by
  obtain ⟨k,o,m,a,draw,goal,lo,hi⟩ := e.plan_time gen
  have age := arr.order bounds draw m a goal
  obtain ⟨role,i,j,name⟩ := receives_key e.signal
  obtain ⟨l,y,g,_,u,_⟩ := name.success typed e (e.real_target gen)
  have d := ((name.checks_before typed u.ok g u.early).mp u.issue).1
  obtain rfl := (J.pages E S.past S.start).unique d draw
  rw [d] at draw
  obtain rfl := Option.some.inj draw
  rw [beat_read E e.valid l] at lo hi
  refine ⟨_,_,_,_,_,_,_,u.survives ?_ (Nat.sub_le _ _) ?_,goal,?_,?_⟩
  · rwa [←beat_read E e.valid]
  · omega
  · omega
  omega


end Dossier
end
end GSH.Mixed.Cold

