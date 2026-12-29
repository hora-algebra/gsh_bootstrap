module

public import GSH.Mixed.Superseded

@[expose] public section

/-!
An earliest actual payment before a shared cut is determined
together with its issuing index. The argument appeals to the
common marked tests even when the numerical amount vanishes.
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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}

variable {y' z' : Incidence.Program α M V D₀ b Aux g.d}
    {w' : Journal α M (Record D₀ M V b Aux) g.d}
    {N r₁ r₂ : Nat}

variable (fin : F.Final) (hv : Listed V)
include fin hv

theorem Arrived.equal_quiet (h : Arrived J E S (x++y)) (k : Arrived J E S (x++y'))
    (a : S.Quiet J E (x++y) x.length) :
    S.Quiet J E (x++y') x.length := by
  induction x using Round.snoc with
  | nil => exact Quiet.initial.down (by simp)
  | append_singleton x d _ =>
    simp only [List.length_append,List.length_singleton,List.append_assoc,
      List.singleton_append] at h k a ⊢
    let e : Waiting J E (erase S.past++x) (d::y) S x := ⟨rfl,h,a⟩
    have seg : Segment L ((erase S.past++x)++d::y') := by
      rw [List.append_assoc];exact k.segment
    have clear : seals (erase S.past++x)=0 := by
      exact Classical.byContradiction (fun no => seg.2 ⟨_,_,rfl,no,by simp⟩)
    exact (e.revise fin hv seg clear).quiet

theorem Arrived.equal_order (h : Arrived J E S (x++y)) (k : Arrived J E S (x++y'))
    (a : S.Due J E (x++y) i x.length d₀) :
    ∃ d, S.Due J E (x++y') i x.length d := by
  by_cases e : y=y'
  · subst y';exact ⟨_,a⟩
  obtain ⟨A,l,_⟩ := Covered.exists J E hv (Capsule.still _)
  let ask : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → Unit := fun _ _ _ => ()
  have views : ∀ j, Bilateral (ask j) := fun _ => Bilateral.left (Observable.fixed ())
  let G := (J.press E A ask).agenda
  have z : G.Synchronized L := Edition.synchronized (J.certified E A ask l.fits fin views)
  have b := h.equal_quiet fin hv k a.2
  have u : G.Common L (erase S.past) x y y' (S.written A) :=
    ⟨h.at_stage l,k.at_stage l,e,List.ne_nil_of_length_pos a.1.positive.1,
      (quiet_iff l h.one).mpr a.2,(quiet_iff l k.one).mpr b⟩
  obtain ⟨d,c,_⟩ := (marked l k.one).mp (u.transfer z ((marked l h.one).mpr ⟨_,a.1,rfl⟩)).1
  exact ⟨d,c,b⟩


end Dossier
end
end GSH.Mixed.Cold

