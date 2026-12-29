module

public import GSH.Mixed.SoundPrefix
public import GSH.Bidding.Range

@[expose] public section

/-! The unshortened predecessor and the unpaid window at a selected visit. -/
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

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


open GSH.Bidding
variable {Θ η : Nat}

theorem regular_of_absent (seen : Attend (F.changed v) q)
    (unmarked : 0<q → ¬Paid v q) :
    F.RegularArrival v q := by
  refine ⟨seen,?_⟩
  obtain ⟨ok,z,h⟩ := seen
  cases z with
  | zero => exact .inl h
  | succ z =>
    let i := (F.changed v).chart.step ((F.changed v).pick 0) z
    have eq : (F.changed v).next i=q := h
    have lt : i<q := eq ▸ (F.changed v).next_adv i
    have live : i<(F.changed v).bound := Nat.lt_trans lt ok
    refine .inr ⟨i,lt,⟨live,z,rfl⟩,?_⟩
    have nr : ¬Paid v ((F.changed v).next i) := by rw [eq];exact unmarked (by omega)
    exact (route_same (π:=v) (P:=F.line (erase v)) live nr).symm.trans eq

theorem Located.regular (l₀ : Located J E v q S w x) (e : Entire J E v)
    (seen : Attend (F.changed v) q)
    (ok : ¬Fire J E v Θ η (block (F.changed v) q)) :
    F.RegularArrival v q ∧
      F.RegularArrival (S.script (x++rest v q)) q ∧
      ∃ r, r≤q ∧ Unpaid F (S.script (x++rest v q)) r q (Θ+1) := by
  obtain ⟨r,after,pend,range⟩ := l₀.mature e ok
  refine ⟨regular_of_absent seen (fun _ bad =>
    ok ⟨_,(e.paid bad).event,Nat.le_refl _,Nat.le_add_right _ _⟩),
    regular_of_absent (l₀.present seen) ?_,r,after,l₀.phase.reached.valid,pend,range⟩
  intro pos
  apply pend
  rcases range with rfl|k
  · exact pos
  apply Nat.lt_of_le_of_ne after
  rintro rfl
  omega


end Dossier
end
end GSH.Mixed.Cold

