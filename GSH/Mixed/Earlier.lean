module

public import GSH.Mixed.PastSign

@[expose] public section

/-!
All earlier ordinary tests of an occupied fresh application
factor through the archive. No separate exception for an
installed forecast or for an adjacent unlike pair remains.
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
namespace Archive



def accepted (J : Dispatching F) (E : Ledger F) (S : RegisterState α M V D₀ b Aux g.d)
    (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :=
  E.permittedStart S.start.past S.first (S.script t) S.first (S.position t i) ∧
  ∀ j, ((S.sample J E t).notice j).present →
    ¬(S.sample J E t).PastRefusal E.times U (i+1) j

theorem effective (ok : Almanac.permitted L (S.script t))
    (h : FirstGap t i) (on : ((S.sample J E t).notice 0).present)
    (due : allows E S.start.past (S.script t) S.first (S.position t i)
      (E.announce (S.script t) (S.position t i))) :
    ¬(S.sample J E t).PastRefusal E.times U (i+1) 0 := by
  rintro ⟨_,_,l,sign⟩
  let d := Message.old (S.start.held S.first)
  change ¬E.beat S.past t 0+d.life<(S.sample J E t).clock (i+1) at l
  rw [E.beat_ok ok,Journal.start,time ok] at l
  have cost : block (F.changed (S.script t)) (S.position t i)≤
      block (F.changed (S.script t)) S.first+d.life := Nat.le_of_not_gt l
  have life : block (F.changed (S.script t)) (S.position t i)-
      block (F.changed (S.script t)) S.first≤d.life := by omega

  unfold Booklet.sign at sign
  rw [query h] at sign
  exact archive_old (u:=S.start) due.1 life on sign

theorem earlier_high (ok : Almanac.permitted L (S.script t)) (h : FirstGap t i)
    (k₁ : headAt S.past≤k) (k₂ : k<S.position t i)
    (hi : Attend (F.changed (S.script t)) k)
    (life : block (F.changed (S.script t)) (S.position t i)≤
      block (F.changed (S.script t)) k+capacity p)
    (test : ¬(E.announce (S.script t) (S.position t i)).isSlot ∨
      block (F.changed (S.script t)) k+E.times.near<
        block (F.changed (S.script t)) (S.position t i))
    (good : accepted J E S t i) :
    ¬Beacon.Signed U (E.voice.row (erase (S.script t)) k)
      (E.announce (S.script t) (S.position t i)).column := by
  intro sign
  let j := localAt S.past t k
  obtain ⟨r,z⟩ := receives k₁ (Nat.le_trans (Nat.le_of_lt k₂) (bounds S.past t i).2)
  have atK : S.position t j=k := z
  have ord : j<i := local_lt h k₂ k₁
  let B := S.sample J E t
  have row : B.notice (j+1)=Message.notice
      (.high (E.voice.row (erase (S.script t)) k) (E.voice.column (erase (S.script t)) k))
        (j+1) := by
    have d : ¬(E.signal S.past t j).isSlot := by
      rw [Ledger.signal,ite_eq_left r,z,E.high_at (w:=S.past.attach t) ok hi]
      exact id

    rw [query r,E.straight d,atK,E.high_at ok hi]
  have age : B.clock (j+1)=block (F.changed (S.script t)) k := by
    rw [time ok,atK]
  apply good.2 (j+1) (by rw [row];trivial)
  refine ⟨by rw [row];exact Nat.succ_lt_succ ord,hidden.mpr ?_,?_,?_⟩
  · rw [row,query h]
    change (_ ↔ (E.announce (S.script t) (S.position t i)).isSlot) ∨
      B.clock (j+1)+_<B.clock (i+1)
    rw [age,time ok]
    exact test.imp (fun a => iff_of_false id a) id
  · unfold Booklet.expires
    rw [row,time ok]
    change ¬B.clock (j+1)+capacity p<_
    rw [age]
    exact Nat.not_lt_of_ge life
  unfold Booklet.sign
  rw [row,query h]
  exact sign

theorem prior (typed : Typed E) (ok : Almanac.permitted L (S.script t))
    (h : FirstGap t i) :
    accepted J E S t i ↔ allows E S.start.past (S.script t) S.first (S.position t i)
      (E.announce (S.script t) (S.position t i)) := by
  constructor
  · intro a
    exact (complete typed ok).mpr ⟨a.1,fun _ r e u life test =>
      earlier_high ok h r e u life test a⟩
  intro a
  refine ⟨((complete typed ok).mp a).1,?_⟩
  rintro (_|j) on
  · exact effective ok h on a
  exact settled_visible typed ok h on a

end Archive
end
end GSH.Mixed.Cold
