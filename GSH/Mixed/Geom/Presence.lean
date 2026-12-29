module

public import GSH.Mixed.Geom.Purity

@[expose] public section

/-! The second presence mark uses the undecided, pre-addition
text. It is needed exactly when a full unmarked short period
survives its first 10d+1 following letters. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Avoider GSH.Sites
open scoped Classical
noncomputable section

variable {α M V D : Type} {d L : Nat}
  {t u v r : Tape α M D d} {x z : Nat} {k : Kind} {j : Fin (3*d+1)} {y : D}
  {p i n m : Nat} {T : Action α M V} {a : α} {s : GSH.Sites.Scale}

structure Clean (f : Nat → Decorated α M) (l r q : Nat) : Prop where
  unmarked : Unmarked f l r
  period : Per f l r q

namespace Clean
variable {f h : Nat → Decorated α M} {l r u v : Nat}

theorem inside (a : Clean f l r p) (lo : l≤u) (hi : v≤r) : Clean f u v p := by
  refine ⟨a.unmarked.inside lo hi,?_⟩
  intro i hi hi'
  exact a.period i (by omega) (by omega)

theorem congr (a : Clean f l r p) (e : ∀ i, l≤i → i<r → f i=h i) : Clean h l r p := by
  refine ⟨fun i lo hi => by rw [←e i lo hi]; exact a.unmarked i lo hi,?_⟩
  intro i lo hi
  rw [←e _ (by omega) hi,←e _ lo (by omega),a.period i lo hi]

theorem more (a : Clean f l r p) (pos : 0<p) (room : l+p ≤ r) (extends1 : f r=f (r-p)) :
    Clean f l (r+1) p := by
  · constructor
    · intro i lo hi
      by_cases early : i<r
      · exact a.unmarked _ lo early
      rw [show i=r by omega,extends1]
      exact a.unmarked _ (by omega) (by omega)
    · intro i lo hi
      by_cases early : i+p<r
      · exact a.period i lo early
      rw [show i+p=r by omega,extends1,show r-p=i by omega]


end Clean

namespace Tape

theorem Active.pure (h : Active t x) (ok : WellFormed L t) (small : n < L)
    (T : Action α M V) (a : α) :
    ∃ p, 0 < p ∧ p ≤ d ∧ Clean (base T a t) (x-n) x p := by
  obtain ⟨k,j,y,r,h,act⟩ := h
  obtain ⟨b⟩ := h.display ok
  have pos := b.valid.positive
  have short := Nat.le_of_lt_succ b.frame.q.isLt
  have actF : b.frame.kind ≠ .passive := b.kind ▸ act
  have long := (b.valid.pure actF).1
  have whereAt := b.place
  unfold width at whereAt
  have eq {i : Nat} (lo : x-n≤i) (hi : i<x) :
      base T a t i = (line a b.frame.writing ((i-(letters b.pre).length:Nat):Int),none) := by
    conv => lhs; rw [b.eq]
    exact base_frame b.valid actF (by omega) (by omega)
  refine ⟨_,pos,short,fun i lo hi => by rw [eq lo hi],?_⟩
  intro i lo hi
  rw [eq (by omega) hi,eq lo (by omega),
    show i+b.frame.q.val-(letters b.pre).length=i-(letters b.pre).length+b.frame.q.val by omega]
  exact congrArg (fun w => (w,none)) (b.valid.periodic a (i-(letters b.pre).length)
    (Nat.zero_le _) (by omega))

def bridge (T : Action α M V) (a : α) (t : Tape α M D d) (x : Nat) : Prop :=
  Active t x ∧ ∃ p, 0<p ∧ p≤d ∧ Clean (base T a t) (x-3*d) (x+10*d+1) p

def signal (T : Action α M V) (a : α) (t : Tape α M D d) (x : Nat) : Decorated α M :=
  if bridge T a t x then ((base T a t x).1,some T.unit) else base T a t x

theorem signal_ext (off : ¬Active t x) : signal T a t x = base T a t x :=
  ite_eq_right (fun h => off h.1)

theorem signal_unmarked (h : (signal T a t x).2=none) :
    signal T a t x=base T a t x ∧ (base T a t x).2=none := by
  unfold signal at *
  split at h
  · contradiction
  next e => rw [ite_eq_right e]; exact ⟨rfl,h⟩

theorem signal_end (h : (letters t).length ≤ x) : (signal T a t x).2 ≠ none := by
  intro c
  have := (signal_unmarked c).2
  rw [base_end h] at this
  contradiction

theorem Active.signal_pure (h : Active t x) (ok : WellFormed L t) (small : n < L)
    (T : Action α M V) (a : α) :
    ∃ p, 0 < p ∧ p ≤ d ∧ Clean (signal T a t) (x-n) x p := by
  obtain ⟨p,pos,le,c⟩ := h.pure ok small T a
  refine ⟨p,pos,le,c.congr ?_⟩
  intro i lo hi
  symm
  apply signal_ext
  intro bad
  have := bad.apart h ok (by omega)
  omega

end Tape
end
end GSH.Mixed.Geom
