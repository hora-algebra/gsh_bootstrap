module

public import GSH.CodeBounds

@[expose] public section

/-!
For each assignment of the fields of a tag we obtain a finite set
of copies. Distinct copies (even in the same field assignment) have
many directed (0,1) differences. Given an arbitrary request z,
the required table may depend on z and on the entire bit string.
-/

set_option autoImplicit false
namespace GSH.Count
open Size
variable {α β ι C F : Type} {l m k : Nat}
abbrev Bits (l : Nat) := Fin l → Bool
abbrev Table (C : Type) (l : Nat) := C → Fin (l+1)
abbrev Sample (C : Type) (l : Nat) := Bits l × Table C l
abbrev Pattern (C : Type) (l : Nat) := Fin l → Option C
abbrev Slot (F : Type) (l c k : Nat) := F × Fin (copies l c k)

def bits (l : Nat) : List (Bits l) := draws [false,true] false (List.finRange l)
def tables [DecidableEq C] (cl : List C) (l : Nat) : List (Table C l) :=
  draws (List.finRange (l+1)) 0 cl
def samples [DecidableEq C] (cl : List C) (l : Nat) := pairs (bits l) (tables cl l)
def patterns (cl : List C) (l : Nat) : List (Pattern C l) :=
  draws (none :: cl.map some) none (List.finRange l)

def weight (a b : Bool) := if a = false ∧ b = true then 6 else 7

noncomputable def diff (x y : Bits l) :=
  mass (List.finRange l) (fun i => ind (x i = false ∧ y i = true))

def wt (x y : Bits l) := product (List.finRange l) (fun i => weight (x i) (y i))

theorem wt_formula (x y : Bits l) : wt x y * 7^(diff x y) = 7^l * 6^(diff x y) := by
  suffices h : ∀ s : List (Fin l),
      product s (fun i => weight (x i) (y i)) *
      7^(mass s (fun i => ind (x i = false ∧ y i = true))) =
        7^s.length * 6^(mass s (fun i => ind (x i = false ∧ y i = true))) by
    simpa only [wt, diff, List.length_finRange] using h (List.finRange l)
  intro s
  induction s with
  | nil => simp [product,mass]
  | cons i t ih =>
    rw [cons,List.length_cons,Nat.pow_succ]
    have eq {ι : Type} (p : ι) (s : List ι) (f : ι → Nat) : product (p::s) f = f p * product s f := rfl
    rw [eq]
    by_cases e : x i = false ∧ y i = true
    · rw [yes e,Nat.pow_add,Nat.pow_add,show weight (x i) (y i) = 6 by simp [weight,e]]
      grind
    · rw [no e,Nat.zero_add,show weight (x i) (y i) = 7 by simp [weight,e]]
      grind

theorem wt_ge (x y : Bits (len m)) (h : diff x y ≤ 2*(64*m)) :
    7^(7*(64*m)) * 6^(2*(64*m)) ≤ wt x y := by
  have a := wt_formula x y
  let r := diff x y
  let n := 2*(64*m) - r
  have e : 2*(64*m) = n+r := by unfold n r; omega
  have d : len m = 7*(64*m)+n+r := by unfold len; omega
  have p := Nat.pow_le_pow_left (show 6 ≤ 7 by decide) n
  have b := Nat.mul_le_mul (Nat.le_refl (7^(7*(64*m)))) (Nat.mul_le_mul_right (6^r) p)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < 7 by decide) (n:=r))
  rw [a,congrArg (7^·) d,e,Nat.pow_add 6,Nat.pow_add 7,Nat.pow_add 7]
  have hh := Nat.mul_le_mul_right (7^r) b
  grind

theorem weight_total (l : Nat) :
    mass (bits l) (fun x => mass (bits l) (fun y => wt x y)) = 27^l := by
  have h := weight_mass [false,true] false (fin_nd l) weight
  rw [List.length_finRange] at h
  exact h

theorem bits_len (l : Nat) : (bits l).length = 2^l := by
  simp [bits, draws_len]

theorem few_pairs (m : Nat) :
    2^m * mass (bits (len m)) (fun x =>
      mass (bits (len m)) (fun y => ind (diff x y < 2*(64*m)))) ≤
      (bits (len m)).length^2 := by
  let t := 7^(7*(64*m)) * 6^(2*(64*m))
  let v := bits (len m)
  have e (x y : Bits (len m)) : ind (diff x y < 2*(64*m)) * t ≤ wt x y := by
    by_cases h : diff x y < 2*(64*m)
    · rw [yes h,Nat.one_mul]
      exact wt_ge x y (Nat.le_of_lt h)
    · simp [no h]
  have h₁ : mass v (fun x => mass v (fun y => ind (diff x y < 2*(64*m)) * t))
                ≤ mass v (fun x => mass v (fun y => wt x y)) :=
    mono fun x _ => mono fun y _ => e x y
  simp only [v,mul',weight_total] at h₁
  have h₂ := Nat.le_trans (Nat.mul_le_mul_left (2^m) h₁) (bit_drop m)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t from
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  rw [Nat.mul_assoc,bits_len,← Nat.pow_mul,Nat.mul_comm (len m),Nat.pow_mul]
  exact h₂

section
variable [DecidableEq C] (cl : List C)

theorem samples_len (l : Nat) : (samples cl l).length = 2^l * (l+1)^cl.length := by
  simp only [samples,pairs_len,bits_len,tables,draws_len,List.length_finRange]

theorem samples_pos (l : Nat) : 0 < (samples cl l).length := by
  rw [samples_len]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))

theorem sample_pairs (m : Nat) :
    2^m * mass (samples cl (len m)) (fun x =>
      mass (samples cl (len m)) (fun y => ind (diff x.1 y.1 < 2*(64*m)))) ≤
      (samples cl (len m)).length^2 := by
  simp only [samples,mass_pairs,pairs_len,const,mul]
  have e := Nat.mul_le_mul_left ((tables cl (len m)).length^2) (few_pairs m)
  grind

theorem far (m : Nat) [DecidableEq ι] {l : List ι} {i j : ι}
    (d : Sample C (len m)) (h : l.Nodup) (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) :
    2^m * mass (draws (samples cl (len m)) d l)
      (fun x => ind (diff (x i).1 (x j).1 < 2*(64*m))) ≤
        (draws (samples cl (len m)) d l).length := by
  let s := samples cl (len m)
  let f := fun x y : Sample C (len m) => ind (diff x.1 y.1 < 2*(64*m))
  have eq := two s d h hi hj ne f
  have e := Nat.mul_le_mul_left (draws s d l).length (sample_pairs cl m)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (samples_pos cl (len m)) (n:=2))
  rw [Nat.mul_assoc,eq]
  rw [← Nat.mul_assoc,Nat.mul_comm _ (2^m),Nat.mul_assoc] at e
  exact e

theorem zeros (u : List (Fin l)) (h : u.length ≤ k) :
    (bits l).length ≤ 2^k * mass (bits l) (fun x => ind (∀ j ∈ u, x j = false)) := by
  obtain ⟨v,nd,n,m⟩ := thin u
  have e := all_mass [false,true] false (fin_nd l) nd (fun i _ => fin_mem i)
    (fun b => b=false)
  have p : mass [false,true] (fun b => ind (b = false)) = 1 := by
    simp [ind,mass]
  simp only [p,Nat.one_pow,Nat.mul_one,m] at e
  rw [Nat.mul_comm] at e
  rw [← show 2^v.length * mass (bits l) (fun x => ind (∀ j ∈ u, x j=false)) =
        (bits l).length from e]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

def fits (t : Bits l → Table C l) (u : List (Fin l)) (x : Sample C l) : Prop :=
  (∀ j ∈ u, x.1 j = false) ∧ x.2 = t x.1

theorem many_fits (hc : ∀ a, a ∈ cl)
    (t : Bits l → Table C l) (u : List (Fin l)) (h : u.length ≤ k) :
    (samples cl l).length ≤ boxes l cl.length k *
        mass (samples cl l) (fun x => ind (fits t u x)) := by
  have full : ∀ f, f ∈ tables cl l := draws_full _ _ _ fin_mem hc
  have a (x : Bits l) :
      ind (∀ j ∈ u, x j=false) ≤ mass (tables cl l) (fun y => ind (fits t u (x,y))) := by
    have e := le_mass (fun y => ind (fits t u (x,y))) (full (t x))
    simpa only [fits,and_true] using e
  have e := Nat.le_trans (zeros u h)
    (Nat.mul_le_mul_left _ (mono (l:=bits l) fun x _ => a x))
  have z := Nat.mul_le_mul_right ((tables cl l).length) e
  simp only [samples, pairs_len, mass_pairs, boxes]
  have p : (tables cl l).length = (l+1)^cl.length := by simp [tables,draws_len]
  rw [← p]
  grind

theorem response [DecidableEq ι] (hc : ∀ a, a ∈ cl)
    (t : Bits l → Table C l) (u : List (Fin l)) (h : u.length ≤ k)
    {js vs : List ι} (nd : js.Nodup) (nv : vs.Nodup)
    (e : ∀ i ∈ vs, i ∈ js) (le : vs.length = copies l cl.length k)
    (d : Sample C l) :
    2^(l^2) * mass (draws (samples cl l) d js)
      (fun x => ind (∀ i ∈ vs, ¬ fits t u (x i))) ≤
        (draws (samples cl l) d js).length := by
  let s := samples cl l
  have a := miss_drop (split s (fits t u)) (many_fits cl hc t u h)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))) (l^2)
  change 2^(l^2) * _ ^ (copies l cl.length k) ≤ s.length^(copies l cl.length k) at a
  have eq := all_mass s d nd nv e (fun x => ¬ fits t u x)
  rw [le] at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (samples_pos cl l) (n:=copies l cl.length k))
  rw [Nat.mul_assoc,eq,← Nat.mul_assoc,Nat.mul_comm (2^(l^2)),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ a

end

/-- The first component is a binary string. The second is the table.
We allow any table requirement indexed by the pattern and the bits.
The bound on the number of requests does not charge it separately. -/
structure Codebook (F C : Type) (l c k : Nat) (want : Pattern C l → Bits l → Table C l) where
  val : Slot F l c k → Sample C l
  apart : ∀ i j, i ≠ j → 2*l ≤ 9 * diff (val i).1 (val j).1
  cover : ∀ (f : F) (p : Pattern C l) (u : List (Fin l)), u.length ≤ k →
    ∃ i, fits (want p) u (val (f,i))

theorem bounded_mem_len {w : Word α} {l : List α} (h : w ∈ boundedWords l k) :
    w.length ≤ k := by
  induction k generalizing w with
  | zero =>
    simp [boundedWords] at h
    simp [h]
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl|e
    · simp
    obtain ⟨a,_,e⟩ := List.mem_flatMap.mp e
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
    exact Nat.succ_le_succ (ih hv)

theorem patterns_len (cl : List C) (l : Nat) :
    (patterns cl l).length = (cl.length+1)^l := by simp [patterns,draws_len]

theorem patterns_full {cl : List C} (hc : ∀ a, a ∈ cl) (l : Nat) :
    ∀ p, p ∈ patterns cl l := by
  apply draws_full _ _ _ _ fin_mem
  intro x
  cases x <;> simp [hc]

set_option maxHeartbeats 300000 in
theorem codebook {s h : Nat} {cl : List C} (hc : ∀ a, a ∈ cl)
    {fl : List F} (hf : ∀ a, a ∈ fl) (hn : fl.Nodup)
    (cs : cl.length ≤ s) (ks : k ≤ s)
    (fs : fl.length ≤ 2^h * (len (rep s h)+1)^s)
    (want : Pattern C (len (rep s h)) → Bits (len (rep s h)) → Table C (len (rep s h))) :
    Nonempty (Codebook F C (len (rep s h)) cl.length k want) := by
  classical
  let m := rep s h
  let L := len m
  let R := copies L cl.length k
  let I := Slot F L cl.length k
  let D := Sample C L
  let is : List I := pairs fl (List.finRange R)
  let ds : List D := samples cl L
  let d : D := (fun _ => false,fun _ => 0)
  let xs := draws ds d is
  let ps := pairs is is
  let qs := pairs fl (pairs (patterns cl L) (boundedWords (List.finRange L) k))
  have mem (i : I) : i ∈ is := pairs_mem.mpr ⟨hf _,fin_mem _⟩
  have nd : is.Nodup := pairs_nd hn (fin_nd _)
  have p : 2*ps.length < 2^m := by
    have he : is.length = fl.length*R := (pairs_len fl (List.finRange R)).trans
      (congrArg (fl.length * ·) (List.length_finRange (n:=R)))
    rw [pairs_len,he,← Nat.pow_two]
    exact pairs_small cs ks fs
  have q : 2*qs.length < 2^(L^2) := by
    simp only [qs,pairs_len,patterns_len]
    have b := bounded_len (List.finRange L) k
    rw [List.length_finRange] at b
    apply Nat.lt_of_le_of_lt _ (requests_small cs ks fs)
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b))
  let P (x : I → D) (ij : I × I) :=
    ij.1 ≠ ij.2 ∧ diff (x ij.1).1 (x ij.2).1 < 2*(64*m)
  let Q (x : I → D) (z : F × Pattern C L × List (Fin L)) :=
    ∀ i : Fin R, ¬fits (want z.2.1) z.2.2 (x (z.1,i))
  have hp (ij : I × I) (_ : ij ∈ ps) :
      2^m * mass xs (fun x => ind (P x ij)) ≤ xs.length := by
    by_cases u : ij.1 ≠ ij.2
    · simp [P,u]
      exact far cl m d nd (mem _) (mem _) u
    · simp [P,u,ind,const]
  have hq (z : F × Pattern C L × List (Fin L)) (hz : z ∈ qs) :
      2^(L^2) * mass xs (fun x => ind (Q x z)) ≤ xs.length := by
    obtain ⟨f,b,u⟩ := z
    have h := bounded_mem_len (pairs_mem.mp (pairs_mem.mp hz).2).2
    let js := (List.finRange R).map (f,·)
    have nj : js.Nodup := nd_map (fun _ _ e => (Prod.mk.inj e).2) (fin_nd R)
    have le : js.length = R := by simp [js]
    have e (x : I → D) :
        Q x (f,b,u) ↔ (∀ i ∈ js, ¬ fits (want b) u (x i)) := by
      simp only [Q,js,List.forall_mem_map]
      exact ⟨fun v i _ => v i, fun v i => v i (fin_mem i)⟩
    simp only [e]
    exact response cl hc (want b) u h nd nj (fun i _ => mem i) le d
  have hl : 0 < xs.length := by
    rw [draws_len]
    exact Nat.pow_pos (samples_pos cl L)
  obtain ⟨x,_,ap,cov⟩ := avoid P Q p q hp hq hl
  refine ⟨x,?_,?_⟩
  · intro i j hij
    have e := ap (i,j) (pairs_mem.mpr ⟨mem _,mem _⟩)
    change ¬(i ≠ j ∧ diff (x i).1 (x j).1 < 2*(64*m)) at e
    have boundEq := Nat.le_of_not_lt (fun h => e ⟨hij,h⟩)
    change 2*len m ≤ 9 * diff (x i).1 (x j).1
    unfold len
    omega
  · intro f b u hu
    apply Classical.byContradiction
    intro no
    have h := cov (f,b,u) (pairs_mem.mpr ⟨hf _,pairs_mem.mpr ⟨patterns_full hc L b,
      mem_boundedWords fin_mem hu⟩⟩)
    exact h (fun i e => no ⟨i,e⟩)

end GSH.Count
