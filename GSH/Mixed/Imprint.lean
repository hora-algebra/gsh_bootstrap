module

public import GSH.Mixed.SoloPost

@[expose] public section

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

variable {action : HAction p M V}

structure Imprint (F : Almanac T R s C L (Record D₀ M V b Aux))
    (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat)
    (action : HAction p M V) : Prop where
  route : Journey (F.line (erase (S.script t))) (F.changed (S.script t)) p.hist i j S.first
  marks : ∀ k, i<k → (Paid (S.script t) k ↔ k=j ∨ k=S.first)
  cache : S.table=Pay.Tape.cut 1 (F.newer (S.script t) S.first)
  state : S.start=⟨action.history,none⟩

theorem imprinted (cut : Canonical x) (valid : Almanac.permitted L (S.script (x++t)))
    (skip : action.post.install=false)
    (rank : RankTrace (F.line (erase (S.script (x++t)))) s.δ action.history.recent
      S.first i j (S.first+headAt x)) (k r : Nat) :
    Imprint F (S.highAdvance F action k r x t) t i j action := by
  refine ⟨?_,?_,highAdvance_table valid ?_,highAdvance_start skip⟩
  · rw [highAdvance_full,highAdvance_first]
    exact highAdvance_journey cut valid rank k r
  · rw [highAdvance_first]
    exact highAdvance_mark cut valid rank k r
  have := rank.1;have := rank.2.1;have := rank.2.2.1
  omega

theorem Imprint.join
    (h : Imprint F S t i j action) (h' : Imprint F S₁ t i' j' action)
    (later : Late F (erase (S.script t)) (erase (S₁.script t)) l l')
    (st : i+l'=i'+l) (mid : j+l'=j'+l) (end₀ : S.first+l'=S₁.first+l)
    (far : (F.line (erase (S.script t))).clock s.δ l+1000*s.δ ≤
      (F.line (erase (S.script t))).clock s.δ i)
    (far' : (F.line (erase (S₁.script t))).clock s.δ l'+1000*s.δ ≤
      (F.line (erase (S₁.script t))).clock s.δ i')
    (time : E.radius+1≤p.hist) (size : 22≤p.hist) :
    Joined E S S₁ t l l' i i' := by
  have a : Parted F (S.script t) (S₁.script t) l l' i i' := by
    refine ⟨later,st,far,far',h.route.left.first,h'.route.left.first,?_⟩
    intro k pos
    rw [h.marks _ (by omega),h'.marks _ (by omega)]
    omega
  have rear : Rear E (S.script t) (S₁.script t) l l' i i' S.first S₁.first := by
    refine ⟨a,by omega,?_,?_,?_,h.route.right.last⟩
    · exact Nat.le_trans (Nat.le_of_lt h.route.lt) h.route.le
    · rw [h.route.blocks]
      omega
    simp only [Almanac.changed,Journal.cost]
    exact h.route.width (F.measured _ later.old) size
  refine ⟨rear,h.state.trans h'.state.symm,?_⟩
  rw [h.cache,h'.cache]
  exact rear.endPart.zero

end Dossier
end
end GSH.Mixed.Cold

