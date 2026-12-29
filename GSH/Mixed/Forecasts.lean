module

public import GSH.Mixed.HorizonHH

@[expose] public section

/-!
Transfer the ordinary questions addressed to the past. An
artificially provided row participates under exactly the same
change of origin as an observed row. The displacement of the
first site need only be known modulo the table orders.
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


namespace Archive

abbrev Forecasts (p : Param) := Tick p → Field p → Prop

def projection (E : Ledger F)
    (w : Journal α M (Record D₀ M V b Aux) g.d) (h : Replacement p)
    (r q : Nat) : Forecasts p :=
  fun k => shelf h r q (batch E w r q)
    (block (F.changed w) q-block (F.changed w) r) k.val

def score (U : Beacon.Tables p) (K : Nat) (u : Forecasts p)
    (origin : Int) (t : Nat) (m : Message p) :=
  ∀ k : Tick p, ∀ f, u k f → k.val+t≤capacity p → pastNeeded K (k.val+t) f m →
    ¬U.channel.table.signed f.row.reveal (U.channel.table.offer origin m.column)

theorem score_eq {h h' : Replacement p} (cap : Captured E h w r q h') :
    score U E.times.near (projection E w h r q) q k m₀ ↔
      archival U E.times.near h' q k m₀ := by
  constructor
  · intro good e f a b
    exact good ⟨e,by omega⟩ f ((cap.all (by omega)).mp a) b
  intro good e f a
  exact good e.val f ((cap.all (by have := e.isLt;omega)).mpr a)

theorem projected {h : Replacement p} (ok : Almanac.permitted L w)
    (site : Attend (F.changed w) q) (lo : r≤q) (hi : q≤i) :
    allows E h w r i m₀ ↔
    score U E.times.near (projection E w h r q) q
      (block (F.changed w) i-block (F.changed w) q) m₀ ∧
      ∀ k, q≤k → k<i → avoid E w i k m₀ := by
  obtain ⟨h',hc,_⟩ := capture ok site E h r h.recent
  rw [score_eq hc,←Captured.test hc lo hi]
  rfl

theorem project_common (h : CommonSite F r w v q) (site : Attend (F.changed w) q)
    (lo : r≤q) (u : Replacement p) (E : Ledger F) :
    projection E w u r q=projection E v u r q := by
  unfold projection
  rw [h.batch_equal site,h.same_block (Nat.le_refl _),h.same_block lo]

open Mix.Residues
theorem move_offer {x y : Int} (same : EqAt U δ x y)
    {a b : Beacon.Future p} (c : ColumnsAt U δ a b) :
    U.channel.table.offer x a=U.channel.table.offer y b := by
  have h := congrArg (U.channel.table.offer x) c
  simp only [Forecast.Table.offer_twice,Int.zero_add] at h
  rw [h]
  have d : (δ+x)%U.total=y%U.total := by
    have v := congr_add (u:=δ) same rfl
    rwa [Int.sub_add_cancel,Int.add_comm x δ] at v
  obtain ⟨f,g,k⟩ := orders U
  simp only [Forecast.Table.offer,Forecast.Table.shift,Channels.table,
    congr_sub (x:=b.atStart.single) rfl (down d f),
    congr_sub (x:=b.atStart.opposite) rfl (down d g),
    congr_sub (x:=b.atStart.binary) rfl (down d k)]

theorem move_score {x y : Int} (same : EqAt U δ x y)
    (d : SignalAt U δ m₀ m₁) (e : m₀.present)
    (u : Forecasts p) (K k : Nat) :
    score U K u x k m₀ ↔ score U K u y k m₁ := by
  simp only [score,pastNeeded,d.slot,move_offer same (d.column e)]

end Archive
end
end GSH.Mixed.Cold
