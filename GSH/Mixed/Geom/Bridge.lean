module

public import GSH.Mixed.Geom.ChainTrace

@[expose] public section

/-! If a rule-2 mark were made, the literal letters would
still continue the old phase at its predicted natural failure.
This allows us to reason from a literal representative even
when a neighboring deletion crosses one of its gaps. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b n : Nat}

namespace Panel

theorem active_length (active : U.frame.kind≠.passive) :
    U.start+80*g.base≤U.stop :=
  Nat.add_le_add_left (U.ready.pure active).1 _

theorem continuation (active : U.frame.kind≠.passive)
    (hyp : bridge T R.letter t U.stop) :
    line R.letter (letters t) U.last=U.run.f U.run.hi ∧ U.last<headAt t := by
  obtain ⟨_,q,pos,small,agree⟩ := hyp
  have := g.positive
  have := U.geometry
  have := U.ok.run.small
  have := K.scales
  have := active_length active
  have run : GSH.Mix.Runs.Local ((U.stop:Int)-3*g.d) ((U.stop:Int)+10*g.d+1) q
      (line R.letter (letters t)) := by
    intro i lo hi
    have eq := congrArg Prod.fst (agree.period i.toNat (by omega) (by omega))
    rw [base_label,base_label,Int.natCast_add,Int.toNat_of_nonneg (by omega)] at eq
    exact eq
  obtain ⟨f,period,part⟩ := GSH.Mix.Runs.extend (Int.ofNat_lt.mpr pos) run
  have equal : U.phase=f := by
    apply fine_wilf (l:=(U.stop:Int)-3*g.d) (r:=U.stop) U.least.1
      (Int.ofNat_lt.mpr pos) U.least.2.1 period (by omega)
    intro i lo hi
    have eq := U.literal (i:=i.toNat) (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at eq
    exact eq.symm.trans (part _ lo (by omega))
  refine ⟨?_,((base_clear _ _ _ _).mp (agree.unmarked U.last (by omega) (by omega))).1⟩
  rw [part _ (by omega) (by omega),←equal,U.natural]
  unfold shift
  rw [Int.sub_add_cancel]

theorem LiteralEnd.no_bridge (clear : U.LiteralEnd) (active : U.frame.kind≠.passive) :
    ¬bridge T R.letter t U.stop := by
  intro hit
  have := U.geometry
  have := U.ok.run.small
  have := continuation active hit
  obtain ⟨_,_,_,_,clean⟩ := hit
  have absent := clean.unmarked U.last (by omega) (by omega)
  exact clear.last (Prod.ext (by rw [base_label,this.1]) absent)

end Panel

def MatchesAt (R : Raw α g) (w : Word α) (t : Tape α M D g.d) (n a c : Nat) :=
  ∀ x j : Nat, n≤x → x<a → j+a=c+x → line R.letter (letters t) j=line R.letter w x

theorem MatchesAt.stops {c : Nat} (read : MatchesAt R w t n a c)
    (live : a≤w.length) (active : U.frame.kind≠.passive)
    (earlier : n≤U.run.hi) (later : U.run.hi<a)
    (place : U.stop+a=c+U.date) :
    ¬bridge T R.letter t U.stop := by
  intro hit
  have := U.point
  have e := read U.run.hi U.last earlier later (by omega)
  exact U.ok.run.support.ends (by omega)
    (e.symm.trans (Panel.continuation active hit).1)

end
end GSH.Mixed.Geom
