module

public import GSH.Mixed.MirrorReplay

@[expose] public section

/-! Induction over all payments up to a prescribed endpoint. -/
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


theorem Mirror.blank (e : Segment L t) (f : Segment L t')
    (same : Smooth R.letter t t' q)
    (live : Alive (F.line t) q) (later : q<F.stop t') :
    Mirror J E (initial α M V _ _ p) t (initial α M V _ _ p) t' q := by
  let S : RegisterState α M V D₀ b Aux g.d := initial _ _ _ _ _ _
  have left : Arrived J E S t := .start e
  have right : Arrived J E S t' := .start f
  refine ⟨left,right,rfl,rfl,rfl,⟨left.valid,right.valid,?_,?_,?_,?_,
    Cold.Pending.clear _ _,Cold.Pending.clear _ _⟩⟩
  · change Smooth _ (erase (Journal.plain t)) (erase (Journal.plain t')) q
    rwa [returns,returns]
  · intro i _
    exact iff_of_false (clear_tag _) (clear_tag _)
  · change Alive (F.line (erase (Journal.plain t))) q
    rwa [returns]
  change q<F.stop (erase (Journal.plain t'))
  rwa [returns]

theorem Arrived.replayed (op : Operative J E) (e : Arrived J E S t)
    (f : Segment L t') (same : Smooth R.letter (erase S.past++t) t' q)
    (live : Alive (F.line (erase S.past++t)) q) (later : q<F.stop t')
    (le : S.first≤q) :
    ∃ S₁ x, erase S₁.past++x=t' ∧ Mirror J E S t S₁ x q ∧
      SameRead J E (erase S.past) (erase S₁.past) := by
  induction e with
  | start e =>
    refine ⟨initial _ _ _ _ _ _,t',rfl,Mirror.blank e f same live later,?_⟩
    intro A X phi read cover test
    exact Replay.empty
  | @paid S t i j d a pay normal ih =>
    rw [advance_first] at le
    rw [advance_erase,List.append_assoc,List.take_append_drop] at same live
    obtain ⟨S₁,x,f',z,g⟩ := ih same live (Nat.le_trans (bounds ..).1 le)
    obtain ⟨e,eq⟩ := z.exists_hit le
    obtain ⟨h,k⟩ := z.discharge op g pay normal e eq le
    refine ⟨_,_,?_,h,k⟩
    rw [advance_erase,List.append_assoc,List.take_append_drop,f']


end Dossier
end
end GSH.Mixed.Cold

