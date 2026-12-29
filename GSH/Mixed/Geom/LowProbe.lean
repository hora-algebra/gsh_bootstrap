module

public import GSH.Mixed.Geom.LowDisplay

@[expose] public section

/-! A deterministic unilateral tape ending eighty base lengths
inside the final frame.  The clock gap used by the observer
lies strictly earlier. -/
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

namespace Control

theorem ends (split : K.runs w=l++F::r) (stop : F.hi=w.length) : r=[] := by
  cases r with
  | nil => rfl
  | cons G r =>
    have order := K.runs_sorted w
    have valid := K.run_valid w
    rw [split] at order valid
    have gt := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 G List.mem_cons_self
    have := g.positive
    have := K.wide
    have := valid.split.2.rest.ready.run.extent (by omega)
    have := valid.split.2.ready.run.ordered valid.split.2.rest.ready.run (by omega) gt
    omega

variable (K : Control R) (w : Word α) (T : Action α M V) (y : Run α → Prior → D)

def probe :=
  match (K.runs w).getLast? with
  | none => []
  | some F => K.onsetTape w T y (K.runs w).dropLast F

theorem last (split : K.runs w=l++[F]) :
    K.probe w T y = K.onsetTape w T y l F := by
  simp [probe,split]

end Control

namespace Panel
variable (act : U.Actual y)
include act

theorem probe (active : U.frame.kind≠.passive) (room : U.run.lo+g.base≤b)
    (last : b≤U.run.hi) :
    (∃ rest, t=K.probe (w.take b) T y ++ rest) ∧
    headAt (K.probe (w.take b) T y)=U.start+80*g.base*U.run.q := by
  obtain ⟨l,r,atU⟩ := act
  obtain ⟨G,r',split,_,stop,_,before,per,_,rest,text⟩ := atU.low_prefix active room last
  have length := Nat.le_trans last U.ok.run.support.right
  have endAt : r'=[] := Control.ends split (by simp [length,stop])
  subst r'
  rw [K.last _ T y split]
  exact ⟨⟨rest,text⟩,by rw [K.onset_length,before,per];rfl⟩

theorem early_point (active : U.frame.kind≠.passive) (room : U.run.lo+g.base≤b)
    (last : b≤U.run.hi) (wide : Wide s g.d L) (size : L≤80*g.base) :
    SamePast t (K.probe (w.take b) T y) (halt s U.left U.frame+400*s.δ) := by
  obtain ⟨⟨rest,text⟩,length⟩ := probe act active room last
  refine ⟨_,rest,[],text,(List.append_nil _).symm,?_⟩
  change _≤headAt _
  rw [length]
  have := Nat.le_mul_of_pos_right (80*g.base) U.ok.run.positive
  have := wide.long
  unfold halt start
  omega

end Panel
end
end GSH.Mixed.Geom
