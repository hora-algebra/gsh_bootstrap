module

public import GSH.Mixed.Source

@[expose] public section

/-!
The high proposal, viewed from the actual start, using a
directed entry for enumeration and the actual default successor
for counting and the primary affine map.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec GSH.Dispatch Journal
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {H E : Type} {p : Param} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {B : Board K H D g.d}
    {o : Ticket p M V}

def highTicket (z : Steady p M V H) (a : Rank p) : Ticket p M V :=
  ⟨.high z.command.1.data.action (z.command.1.data.options a).goal,z.amount⟩

def highResult (z : Steady p M V H) (a : Rank p) :=
  if (z.command.1.data.options a).fresh then some (highTicket z a) else none

namespace Almanac
variable (F S B)

def hRank := requestedRank p s.δ F.line (F.okHigh S B) (F.firstAt S B)

theorem h_rank : Arc (F.hRank S B) :=
  F.cold.toTiming.requested p s.δ (F.arc_entry S B)
    (fun _ _ ok => ⟨ok.1.1,(F.first_bounds S B ok).1⟩)

def askHigh (w : Journal α M D g.d) (i j : Nat) : Option (Ticket p M V) :=
  if (permitted L w ∧ Attend (F.changed w) i) ∧
      (WellFormed L (erase w) ∧ j<(F.line (erase w)).bound ∧
        (F.line (erase w)).next i=j)
  then (F.hRank S B (erase w) i j).bind (highResult (F.steady S B (erase w) i))
  else none

theorem h_ask : Arc (F.askHigh S B) := by
  apply ((F.recorded.attended.left.two F.cold.successor.erase And).two
    ((F.h_rank S B).erase.two (F.steady_marked S B).erase.left
       (fun a z => a.bind (highResult z)))
    (fun e v => if e then v else none)).congr
  intro w i j _ _
  unfold askHigh
  split <;> rfl

variable {F S B}

theorem h_valid :
    F.askHigh S B w i j=some o ↔
      Attend (F.changed w) i ∧ (F.line (erase w)).next i=j ∧
      ∃ a, F.hRank S B (erase w) i j=some a ∧
        (highResult (F.steady S B (erase w) i) a=some o) := by
  unfold askHigh
  constructor
  · split
    · next h => exact fun g => ⟨h.1.2,h.2.2.2,Option.bind_eq_some_iff.mp g⟩
    simp
  rintro ⟨att,rfl,a,s₁,s₂⟩
  have ok := (rank_valid.mp s₁).1.1
  rw [ite_eq_left ⟨⟨ok.1,att⟩,ok.1,ok.2.2.2.1,rfl⟩,s₁]
  exact s₂

theorem h_next (prompt : F.Prompt S B) (h : CommonSite F r w v q)
    (after : r≤i) (att : Attend (F.changed w) i)
    (before : block (F.changed w) i<block (F.changed w) q)
    (hi : j≤q) {a : Rank p} (seen : F.hRank S B (erase w) i j=some a) :
    F.hRank S B (erase v) i j=some a := by
  obtain ⟨ok,l,e⟩ := rank_valid.mp seen
  have k := h.completed after att before ok.1.2.2.1
  have xx := (k.seen prompt).eq ok.2
  have lim := Nat.le_trans l.after hi
  apply rank_valid.mpr
  refine ⟨(k.ok_iff prompt).mp ok,?_,?_⟩
  · rw [←xx]
    exact (h.raw.visible h.here.2 hi).mp l
  rw [←xx,←h.raw.slot h.here.2 lim hi]
  exact e

def highSource (prompt : F.Prompt S B) (pos : 0<m) : Source F p m where
  ask := F.askHigh S B
  finite := F.h_ask S B
  unique := by
    intro w i j k o u e d
    exact (h_valid.mp e).2.1.symm.trans (h_valid.mp d).2.1
  stable := by
    intro r w v q i j o h after old le hi open₀
    obtain ⟨a,e,k,seen,x⟩ := h_valid.mp open₀
    have l := Nat.le_of_lt hi
    have b : block (F.changed w) i<block (F.changed w) q := by omega
    apply h_valid.mpr
    refine ⟨(h.same_visit (Nat.le_trans le l)).mp a,
      (h.follows after a b).symm.trans e,k,h_next prompt h after a b l seen,?_⟩
    rwa [←(h.issued prompt after a b).1]

end Almanac
end
end GSH.Mixed.Cold
