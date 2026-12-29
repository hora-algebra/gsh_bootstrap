import BinaryStar
import Complements

/-!
# Sparse deletion with prescribed endpoints and parity

Within a product of short blocks, a sparse word has at most one mark
per block. We can discard the block containing the second mark if at
least three marks are present. This leaves a nonempty piece on either
side, so both endpoints survive.
-/

set_option autoImplicit false
namespace Endpoint
open GSH GSH.PositiveForm
open ComplementBound (Ordinary edge sparse_edge sparse_reverse sparse_delete head_keep tail_keep)

/-- Any choice of endpoints and parity occurs with arbitrarily many
arbitrarily well-separated marks. -/
theorem realize (g : Nat) (f l t : Bool) :
    ∃ w : Word Bool, w.head? = some f ∧ w.getLast? = some l ∧
      (decide (w.count true % 2 = 1)) = t ∧ Sparse g w ∧ g < w.count true := by
  let extra := xor t (xor f l)
  obtain ⟨u, sp, count⟩ := Sparse.many g (2*(g+1) + extra.toNat)
  let w := edge g f ++ u ++ (edge g l).reverse
  have safe : Sparse g w := by
    simpa [w] using sparse_reverse (sparse_edge (sparse_reverse (sparse_edge sp f)) l)
  have eq : w.count true = u.count true + f.toNat + l.toNat := by
    cases f <;> cases l <;> simp [w, edge, List.count_replicate] <;> omega
  refine ⟨w, rfl, ?_, ?_, safe, by omega⟩
  · unfold w
    rw [List.getLast?_append, List.getLast?_reverse]
    rfl
  · rw [eq, count]
    unfold extra
    cases f <;> cases l <;> cases t <;> simp <;> omega

/-- Delete the block containing the mark of index k (starting at zero).
Exactly k marks occur strictly to its left. -/
private theorem drop_at {L : Lang Bool} {m : Nat} {w : Word Bool}
    (bound : ∀ u, L u → u.length ≤ m) (hw : Iter L w)
    (sp : Sparse m w) (k : Nat) (enough : k < w.count true) :
    ∃ p u q, w = p ++ u ++ q ∧ p.count true = k ∧ u.count true = 1 ∧
      u.length ≤ m ∧ Iter L (p ++ q) := by
  induction hw generalizing k with
  | nil => simp at enough
  | @cons x y hx hy ih =>
    have one := sp.left.small (bound _ hx)
    rw [List.count_append] at enough
    by_cases here : k < x.count true
    · exact ⟨[], x, y, rfl, by simp; omega, by omega, bound _ hx, hy⟩
    obtain ⟨p, u, q, rfl, left, mark, size, rest⟩ :=
      ih sp.right (k - x.count true) (by omega)
    refine ⟨x ++ p, u, q, by simp [List.append_assoc], ?_, mark, size, ?_⟩
    · rw [List.count_append]
      omega
    · rw [List.append_assoc]
      exact .cons hx rest

/-- The threshold is additive under concatenation. Delete inside
whichever of the two subwords exceeds its own threshold. -/
private theorem middle (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1) :
    ∃ n : Nat, ∀ w : Word Bool, e.eval w → Sparse n w → n < w.count true →
      ∃ p u q, w = p ++ u ++ q ∧ 0 < p.count true ∧ 0 < q.count true ∧
        u.count true = 1 ∧ u.length ≤ n ∧ e.eval (p ++ q) := by
  induction e with
  | empty => exact ⟨0, fun _ hw => (show False from hw).elim⟩
  | eps =>
    refine ⟨0, ?_⟩
    intro w hw _ many
    simp [show w = [] from hw] at many
  | atom a =>
    refine ⟨1, ?_⟩
    intro w hw _ many
    have le : w.count true ≤ w.length := List.count_le_length
    rw [show w = [a] from hw] at le many
    exact (Nat.not_lt_of_ge le many).elim
  | compl => exact (show False from pos).elim
  | star e _ =>
    simp only [Expr.height] at h
    have finite : Ordinary 0 e.eval := ⟨e, pos, by omega, rfl⟩
    obtain ⟨m, bound⟩ := finite.maxLength
    refine ⟨m+2, ?_⟩
    intro w hw sp many
    obtain ⟨p, u, q, rfl, first, mark, size, rest⟩ :=
      drop_at bound hw (sp.shrink (by omega)) 1 (by omega)
    rw [List.count_append, List.count_append] at many
    exact ⟨p, u, q, rfl, by omega, by omega, mark, by omega, rest⟩
  | sum e f ih jh =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    obtain ⟨n, left⟩ := ih pos.1 (by omega)
    obtain ⟨m, right⟩ := jh pos.2 (by omega)
    refine ⟨n+m, ?_⟩
    intro w hw sp many
    rcases hw with he | hf
    · obtain ⟨p, u, q, eq, a, b, mark, size, rest⟩ :=
        left w he (sp.shrink (by omega)) (by omega)
      exact ⟨p, u, q, eq, a, b, mark, by omega, Or.inl rest⟩
    · obtain ⟨p, u, q, eq, a, b, mark, size, rest⟩ :=
        right w hf (sp.shrink (by omega)) (by omega)
      exact ⟨p, u, q, eq, a, b, mark, by omega, Or.inr rest⟩
  | cat e f ih jh =>
    simp only [Expr.height] at h
    change e.ComplementFree ∧ f.ComplementFree at pos
    obtain ⟨n, left⟩ := ih pos.1 (by omega)
    obtain ⟨m, right⟩ := jh pos.2 (by omega)
    refine ⟨n+m, ?_⟩
    rintro _ ⟨x, y, hx, hy, rfl⟩ sp many
    rw [List.count_append] at many
    by_cases big : n < x.count true
    · obtain ⟨p, u, q, rfl, a, b, mark, size, rest⟩ :=
        left x hx (sp.left.shrink (by omega)) big
      exact ⟨p, u, q ++ y, by simp [List.append_assoc], a, by rw [List.count_append]; omega,
        mark, by omega, p ++ q, y, rest, hy, by simp [List.append_assoc]⟩
    · obtain ⟨p, u, q, rfl, a, b, mark, size, rest⟩ :=
        right y hy (sp.right.shrink (by omega)) (by omega)
      exact ⟨x ++ p, u, q, by simp [List.append_assoc], by rw [List.count_append]; omega, b,
        mark, by omega, x, p ++ q, hx, rest, by simp [List.append_assoc]⟩

/-- Deletion preserves both endpoints and any prescribed final spacing. -/
theorem trim_sparse (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1) (g : Nat) :
    ∃ N : Nat, ∀ w : Word Bool, e.eval w → Sparse N w → N < w.count true →
      ∃ v : Word Bool, e.eval v ∧ v.head? = w.head? ∧ v.getLast? = w.getLast? ∧
        v.count true + 1 = w.count true ∧ Sparse g v := by
  obtain ⟨n, cut⟩ := middle e pos h
  refine ⟨g+n, ?_⟩
  intro w hw sp many
  obtain ⟨p, u, q, rfl, a, b, mark, size, rest⟩ :=
    cut w hw (sp.shrink (by omega)) (by omega)
  have left : p ≠ [] := by intro eq; simp [eq] at a
  have right : q ≠ [] := by intro eq; simp [eq] at b
  refine ⟨p ++ q, rest, ?_, ?_, ?_, sparse_delete sp (by omega)⟩
  · rw [List.append_assoc, head_keep left, head_keep left]
  · rw [tail_keep right, tail_keep right]
  · simp only [List.count_append]
    omega

theorem trim (e : Expr Bool) (pos : e.ComplementFree) (h : e.height ≤ 1) :
    ∃ N : Nat, ∀ w : Word Bool, e.eval w → Sparse N w → N < w.count true →
      ∃ v : Word Bool, e.eval v ∧ v.head? = w.head? ∧ v.getLast? = w.getLast? ∧
        v.count true + 1 = w.count true := by
  obtain ⟨N, cut⟩ := trim_sparse e pos h 0
  refine ⟨N, ?_⟩
  intro w hw sp many
  obtain ⟨v, hv, a, b, count, -⟩ := cut w hw sp many
  exact ⟨v, hv, a, b, count⟩

end Endpoint

set_option autoImplicit false

namespace SharpCounts
open GSH GSH.PositiveForm
open BinaryStar (W odd color target odd_append)
open ComplementBound (Ordinary Form head_keep tail_keep)

variable {P R : Lang Bool} {i : Bool}
private theorem difference {x u v : W} {f l : Bool}
    (h : target i (x++v)) (k : target i (u++v))
    (fx : (x++v).head? = some f) (fu : (u++v).head? = some (!f))
    (lv : v.getLast? = some l) : (odd x ^^ odd u) = l := by
  have ne : v ≠ [] := by intro z; simp [z] at lv
  unfold target color at h k
  rw [odd_append,fx,tail_keep ne,lv] at h
  rw [odd_append,fu,tail_keep ne,lv] at k
  have finite : ∀ a b c d f l : Bool,
      (a ^^ c ^^ (f && l)) = d → (b ^^ c ^^ ((!f) && l)) = d → (a ^^ b) = l := by decide
  exact finite (odd x) (odd u) (odd v) i f l h k

/-- Once every pair of endpoints is present and the last letter can be
taken in the second factor, a nonempty first factor is impossible. -/
theorem rigidity (sound : ∀ x v, P x → R v → target i (x++v))
    (cover : ∀ f l : Bool, ∃ u v, P u ∧ R v ∧
      (u++v).head? = some f ∧ v.getLast? = some l) :
    ∀ x, P x → x = [] := by
  intro x hx
  cases e : x.head? with
  | none => exact List.head?_eq_none_iff.mp e
  | some f =>
    obtain ⟨u,v,hu,hv,fu,lv⟩ := cover (!f) (!(odd x))
    have ne : x ≠ [] := by intro z; simp [z] at e
    have parity := difference (sound x v hx hv) (sound u v hu hv)
      ((head_keep ne).trans e) fu lv
    have nonempty : u ≠ [] := by
      intro z
      rw [z,show odd [] = false from rfl,Bool.xor_false] at parity
      cases k : odd x <;> simp [k] at parity
    rw [head_keep nonempty] at fu
    obtain ⟨_,w,_,hw,_,lw⟩ := cover f (odd x)
    have other := difference (sound x w hx hw) (sound u w hu hw)
      ((head_keep ne).trans e) ((head_keep nonempty).trans fu) lw
    rw [other] at parity
    cases k : odd x <;> simp [k] at parity

theorem reverse_same (w : W) : target i w.reverse ↔ target i w := by
  simp [target,color,odd,Bool.and_comm]

theorem rigidity_right (sound : ∀ x v, P x → R v → target i (x++v))
    (cover : ∀ f l : Bool, ∃ u v, P u ∧ R v ∧
      u.head? = some f ∧ (u++v).getLast? = some l) :
    ∀ v, R v → v = [] := by
  have sub (x y : W) (hx : R x.reverse) (hy : P y.reverse) : target i (x++y) := by
    rw [← reverse_same,List.reverse_append]
    exact sound _ _ hy hx
  have all (f l : Bool) : ∃ x y : W, R x.reverse ∧ P y.reverse ∧
      (x++y).head? = some f ∧ y.getLast? = some l := by
    obtain ⟨u,v,hu,hv,a,b⟩ := cover l f
    exact ⟨v.reverse,u.reverse,by simpa using hv,by simpa using hu,
      by rwa [← List.reverse_append,List.head?_reverse],by rwa [List.getLast?_reverse]⟩
  intro v hv
  have eq := rigidity (P:=fun w => R w.reverse) (R:=fun w => P w.reverse)
    sub all v.reverse (by simpa using hv)
  simpa using congrArg List.reverse eq

/-- Removing precisely one occurrence of b, while keeping both ends,
interchanges the two languages. -/
theorem toggle {v w : W} (front : v.head? = w.head?) (back : v.getLast? = w.getLast?)
    (step : v.count true + 1 = w.count true) (h : target i w) : ¬ target i v := by
  have flip : odd v = !odd w := by
    unfold odd
    by_cases vh : v.count true % 2 = 1 <;> by_cases wh : w.count true % 2 = 1 <;>
      simp [vh,wh] <;> omega
  unfold target color at h ⊢
  rw [front,back,flip,← h]
  cases odd w <;> cases w.head?.getD false <;> cases w.getLast?.getD false <;> decide

theorem opposite (w : W) : target (!i) w ↔ ¬ target i w := by
  unfold target
  cases color w <;> cases i <;> decide


theorem witnesses (i : Bool) (n : Nat) (f l : Bool) :
    ∃ w, target i w ∧ w.head? = some f ∧ w.getLast? = some l ∧
      Sparse n w ∧ n < w.count true := by
  obtain ⟨w,h,k,parity,sp,many⟩ := Endpoint.realize n f l (i ^^ (f && l))
  refine ⟨w,?_,h,k,sp,many⟩
  unfold target color odd
  rw [parity,h,k]
  cases f <;> cases l <;> cases i <;> rfl

theorem cutoff (O : Ordinary 1 P) :
    ∃ n, ∀ w, Sparse n w → n < w.count true → (∀ z, P z → target i z) → ¬ P w := by
  obtain ⟨e,positive,h,rfl⟩ := O
  obtain ⟨n,k⟩ := Endpoint.trim_sparse e positive h 0
  refine ⟨n,fun w sp many sub yes => ?_⟩
  obtain ⟨v,hv,a,b,c,_⟩ := k w yes sp many
  exact toggle a b c (sub w yes) (sub v hv)

/-- Neither endpoint-dependent parity language has a one-complement form. -/
theorem no_form (i : Bool) : ¬ Form 1 (target i) := by
  rintro ⟨F,P,H,Q,hF,hP,hH,hQ,eq⟩
  have fsub (w) (hw : F w) : target i w := by rw [eq]; exact .inl hw
  have prod (u z v) (hu : P u) (hz : ¬ H z) (hv : Q v) : target i (u++z++v) := by
    rw [eq]
    exact .inr ⟨u,_,hu,⟨z,v,hz,hv,rfl⟩,List.append_assoc ..⟩
  obtain ⟨m,cf⟩ := cutoff (i:=i) hF
  obtain ⟨n,cp⟩ := cutoff (i:=i) hP
  obtain ⟨r,cq⟩ := cutoff (i:=i) hQ
  have all (f l : Bool) : ∃ u z v, P u ∧ ¬ H z ∧ Q v ∧
      (u++z).head? = some f ∧ (z++v).getLast? = some l ∧
      (u++(z++v)).head? = some f ∧ (u++z++v).getLast? = some l := by
    obtain ⟨w,yes,front,back,sp,many⟩ := witnesses i (m+n+r) f l
    have noF := cf w (sp.shrink (by omega)) (by omega) fsub
    rw [eq] at yes
    obtain ⟨u,_,hu,⟨z,v,hz,hv,rfl⟩,rfl⟩ := Or.resolve_left yes noF
    have right : z++v ≠ [] := by
      intro nil
      have sub (a) (ha : P a) : target i a := by
        have h := prod a z v ha hz hv
        rwa [List.append_assoc,nil,List.append_nil] at h
      rw [nil,List.append_nil] at sp many
      exact cp _ (sp.shrink (by omega)) (by omega) sub hu
    have left : u++z ≠ [] := by
      intro nil
      have sub (a) (ha : Q a) : target i a := by
        have h := prod u z a hu hz ha
        rwa [nil,List.nil_append] at h
      rw [← List.append_assoc,nil,List.nil_append] at sp many
      exact cq _ (sp.shrink (by omega)) (by omega) sub hv
    exact ⟨u,z,v,hu,hz,hv,by rwa [← List.append_assoc,head_keep left] at front,
      by rwa [tail_keep right] at back,front,by rwa [List.append_assoc]⟩
  have pre : ∀ u, P u → u = [] := by
    apply rigidity (i:=i) (R:=join (neg H) Q)
    · rintro u _ hu ⟨z,v,hz,hv,rfl⟩
      rw [← List.append_assoc]
      exact prod u z v hu hz hv
    · intro f l
      obtain ⟨u,z,v,hu,hz,hv,_,last,first,_⟩ := all f l
      exact ⟨u,z++v,hu,⟨z,v,hz,hv,rfl⟩,first,last⟩
  have post : ∀ v, Q v → v = [] := by
    apply rigidity_right (i:=i) (P:=join P (neg H))
    · rintro _ v ⟨u,z,hu,hz,rfl⟩ hv
      exact prod u z v hu hz hv
    · intro f l
      obtain ⟨u,z,v,hu,hz,hv,first,_,_,last⟩ := all f l
      exact ⟨u++z,v,⟨u,z,hu,hz,rfl⟩,hv,first,last⟩
  have bad (w) (h : target (!i) w) : H w := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨u,_,v,hu,_,hv,_⟩ := all false false
    have yes := prod u w v hu miss hv
    rw [pre u hu,post v hv,List.nil_append,List.append_nil] at yes
    exact (opposite w).mp h yes
  obtain ⟨d,pos,ht,rfl⟩ := hH
  obtain ⟨N,cut⟩ := Endpoint.trim_sparse d pos ht m
  obtain ⟨w,opp,_,_,sp,many⟩ := witnesses (!i) (N+m+1) false false
  obtain ⟨v,hv,a,b,c,vs⟩ := cut w (bad w opp) (sp.shrink (by omega)) (by omega)
  have yes : target i v := Classical.byContradiction fun miss =>
    toggle a b c opp ((opposite v).mpr miss)
  have noF := cf v vs (by omega) fsub
  rw [eq] at yes
  obtain ⟨u,_,hu,⟨z,t,hz,ht',rfl⟩,rfl⟩ := Or.resolve_left yes noF
  rw [pre u hu,post t ht',List.nil_append,List.append_nil] at hv
  exact hz hv

/-- Both targets need a star, even with unrestricted use of complement. -/
theorem height_lower (i : Bool) : ¬ AtMost 0 (target i) := by
  intro h
  obtain ⟨_,s⟩ := BinaryStar.stable h
  have exactOn : BinaryStar.Agree 0 i (target i) := fun _ _ => Iff.rfl
  exact exactOn.unstable s

theorem needs_two_complements (i : Bool) (e : Expr Bool)
    (eq : e.eval = target i) (ht : e.height ≤ 1) : 2 ≤ e.complementCount := by
  apply Nat.le_of_not_gt
  intro small
  apply no_form i
  exact (ComplementBound.one_complement_iff BinaryStar.listed _).mp ⟨e,eq,ht,by omega⟩

/-- A single binary example attains both operator bounds simultaneously.
The star lower bound holds with no constraint on complement occurrences
or nesting. The complement lower bound assumes star height at most one. -/
theorem simultaneous (i : Bool) :
    Regular (target i) ∧ ¬ AtMost 0 (target i) ∧
    (∃ e : Expr Bool, e.eval = target i ∧ e.height = 1 ∧ e.starCount = 2 ∧
       e.complementCount = 2 ∧ e.complementHeight = 1) ∧
    ∀ e : Expr Bool, e.eval = target i →
       2 ≤ e.starCount ∧ (e.height ≤ 1 → 2 ≤ e.complementCount) :=
  ⟨BinaryStar.regular i,height_lower i,(BinaryStar.optimal i).1,fun e eq =>
    ⟨BinaryStar.necessary i e eq,needs_two_complements i e eq⟩⟩

theorem universal (s c : Nat) :
    (∀ {A : Type}, Listed A → ∀ L : Lang A, Regular L →
      ∃ e : Expr A, e.eval = L ∧ e.height ≤ 1 ∧ e.starCount ≤ s ∧
        e.complementCount ≤ c ∧ e.complementHeight ≤ 1) ↔ 2 ≤ s ∧ 2 ≤ c := by
  constructor
  · intro all
    obtain ⟨e,eq,ht,k,m,_⟩ := all BinaryStar.listed _ (BinaryStar.regular false)
    obtain ⟨p,q⟩ := (simultaneous false).2.2.2 e eq
    exact ⟨Nat.le_trans p k,Nat.le_trans (q ht) m⟩
  · rintro ⟨_,_⟩ A h L reg
    obtain ⟨e,eq,ht,a,b,d⟩ := two_stars h L reg
    exact ⟨e,eq,by omega,by omega,by omega,by omega⟩

end SharpCounts

#print BinaryStar.odd
#print BinaryStar.color
#print BinaryStar.target
#check SharpCounts.simultaneous
#check SharpCounts.universal
#print axioms SharpCounts.no_form
#print axioms SharpCounts.height_lower
#print axioms SharpCounts.needs_two_complements
#print axioms SharpCounts.simultaneous
#print axioms SharpCounts.universal
