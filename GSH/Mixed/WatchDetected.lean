module

public import GSH.Mixed.WatchPrediction

@[expose] public section

/-! A certified general reference forces the earlier unilateral veto
even if the rank in the actual future has no matching position. -/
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

theorem no_terminal (draw : (J.pages E S.past S.start).draw t key k=some o)
    (gen : o.plan.aim.target=.general length₀ rank) :
    ((S.sample J E t).request key).terminal=false := by
  by_cases a : ∃ z : Nat × Bid p M V, J.applyFor E S.past S.start t key z.1 z.2
  · obtain ⟨⟨j,d⟩,u₀⟩ := a
    change J.applyFor E S.past S.start t key j d at u₀
    rw [show (S.sample J E t).request key=_ from Dispatching.charge (A:=Capsule.still _) u₀]
    obtain ⟨l,o',d',ok,rfl⟩ := u₀
    obtain rfl := (J.pages E S.past S.start).unique draw d'
    rw [draw] at d'
    obtain rfl := Option.some.inj d'
    change decide (o.plan.mode=Pay.Mode.terminalV)=false
    apply decide_eq_false
    rw [Mandate.terminal ok.2.1,Aim.Ends,gen]
    exact nofun
  dsimp only [sample,Dispatching.record,Ledger.book]
  rw [Shots.request,dite_eq_right a]
  rfl

theorem watch_key (d : Watch J E (S.script t) S.start S.first q role i j k cut₀ o)
    (last : q≤headAt (S.script t)) :
    ∃ key, Speaker E S t key role i j := by
  rcases d.issue with ⟨eq,base,same,_⟩|⟨kind,done,_⟩
  · subst j i role;exact ⟨_,.old⟩
  obtain ⟨e,n⟩ := receives (w:=S.past) (t:=t) d.past (Nat.le_trans d.early (Nat.le_trans d.anchor last))
  have h : S.position t (localAt S.past t i)=i := n
  have z₁ := Speaker.fresh (E:=E) (S:=S) e
  rw [h,done,kind] at z₁
  exact ⟨_,z₁⟩

theorem detected
    (d : Watch J E (S.script t) S.start S.first q role i j k
      (block (F.changed (S.script t)) q-η) o)
    (last : q≤headAt (S.script t)) (typed : Archive.Typed E)
    (gen : o.plan.aim.target=.general length₀ rank)
    (after : block (F.changed (S.script t)) k+length₀≤block (F.changed (S.script t)) q+Θ)
    (before : block (F.changed (S.script t)) q≤block (F.changed (S.script t)) k+length₀+400) :
    ∃ key, S.Hazard J E t Θ η (block (F.changed (S.script t)) q) key := by
  obtain ⟨key,name⟩ := watch_key d last
  obtain ⟨gap,h⟩ := receives (w:=S.past) (t:=t) (Nat.le_trans d.past d.early)
    (Nat.le_trans d.anchor last)
  have c : S.position t (localAt S.past t k)=k := h
  obtain ⟨draw,past⟩ := (name.checks_before (J:=J) (o:=o) typed d.ok gap (by rw [c];exact d.early)).mp
    (by rw [c];exact d.issue)
  refine ⟨key,?_,_,o,length₀,rank,draw,gen,?_,?_⟩
  · exact survives _ _ _ ((name.shown J).mpr d.source) (no_terminal draw gen)
      past ((name.slot_test J).mpr d.passed) ((name.clear J d.ok).mp d.clear)
      (name.predicted J d.ok d.prediction)
  · rwa [beat_read E d.ok,c]
  rwa [beat_read E d.ok,c]


end Dossier
end
end GSH.Mixed.Cold

