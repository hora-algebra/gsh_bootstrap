module

public import GSH.Mixed.Geom.ReadFront
public import GSH.Mixed.Geom.Singles

@[expose] public section

/-! A physical low sender can evaluate the entire front from
the actual clipped prefix. Nonemptiness need be true only on
the mathematical word, not on the truncated support. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k h : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}

theorem Fragment.take (R : Raw α g) (small : b≤w.length) :
    Fragment R w (w.take b) 0 b :=
  ⟨small,by simp [small],fun _ lo hi => (take_line (a:=R.letter) small _ lo hi).symm⟩

theorem Fragment.end_block (frag : Fragment R w w' 0 b)
    (f : F.Yes R w (2*K.pre)) (g' : G.Yes R w' (2*K.pre))
    (start : F.lo=G.lo) (room : F.lo+g.base≤b) (last : b≤F.hi)
    (exact : w'.length=b) : G.hi=b := by
  have := K.margins
  have := g'.support.right
  obtain ⟨phase,_⟩ := frag.phase f g' (Nat.zero_le _) start (by omega)
  have := g'.support.left
  by_cases ready : G.hi=b
  · exact ready
  apply False.elim
  apply g'.support.ends (by omega)
  rw [←frag.agree _ (by omega) (by omega),←phase,f.support.letters _ (by omega) (by omega)]

theorem Panel.At.low_prefix (atU : U.At y l r)
    (active : U.frame.kind≠.passive) (room : U.run.lo+g.base≤b)
    (last : b≤U.run.hi) :
    ∃ G : Run α, ∃ r', K.runs (w.take b)=l++G::r' ∧ G.lo=U.run.lo ∧ G.hi=b ∧
      K.next (w.take b) .first l=U.prior ∧ K.before (w.take b) T y .first l G=U.left ∧
      G.q=U.run.q ∧ G.f=U.run.f ∧
      ∃ rest, t=K.onsetTape (w.take b) T y l G ++ rest := by
  have length := Nat.le_trans last U.ok.run.support.right
  have frag := Fragment.take R length
  obtain ⟨G,r',split,align,prior,before,rest,showing⟩ :=
    frag.display atU.split active room (show SameValues K w y y 0 b from
      fun _ _ _ _ _ => rfl) T
  have := K.margins
  have g' := (K.mem_runs (w.take b)).mp (show G∈K.runs (w.take b) by rw [split];simp)
  obtain ⟨phase,per⟩ := frag.phase U.ok.run g' (Nat.zero_le _) align (by omega)
  exact ⟨G,r',split,align.symm,frag.end_block U.ok.run g' align room last (by simp [length]),
    prior.symm.trans atU.fromPrior.symm,before.symm.trans atU.preceding.symm,
    per.symm,phase.symm,rest,atU.project.trans showing⟩

theorem Group.Good.onset (h : B.Good K w) (exposed : 98*g.base≤B.x) :
    B.run.lo+g.base≤B.first R ∧ B.first R≤B.run.hi := by
  have := h.bounds
  have := Nat.le_mul_of_pos_right B.x h.1.positive
  have := Group.Good.left_length B R
  omega

end
end GSH.Mixed.Geom
