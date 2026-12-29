module

public import GSH.Language

@[expose] public section

/-!
Star-free expressions admit a uniform stabilization exponent for word powers
in arbitrary left and right contexts.
-/

set_option autoImplicit false

namespace GSH

def Aperiodic {A : Type} (L : Lang A) : Prop :=
  ∃ n : Nat, ∀ x y z : Word A,
    L (x ++ (List.replicate n y).flatten ++ z) ↔
      L (x ++ (List.replicate (n+1) y).flatten ++ z)

namespace Aperiodic

variable {A : Type}

abbrev copies (n : Nat) (y : Word A) : Word A :=
  (List.replicate n y).flatten

theorem copies_add (i j : Nat) (y : Word A) :
    copies (i+j) y = copies i y ++ copies j y := by
  rw [copies, ← List.replicate_append_replicate, List.flatten_append]

theorem copies_succ (n : Nat) (y : Word A) :
    copies (n+1) y = y ++ copies n y := by
  rw [copies, List.replicate_succ, List.flatten_cons]

private theorem le_copies_length (n : Nat) {y : Word A} (hy : y ≠ []) :
    n ≤ (copies n y).length := by
  have positive := List.length_pos_iff.mpr hy
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [copies_succ, List.length_append]
    omega

def StableAt (L : Lang A) (n : Nat) : Prop :=
  ∀ x y z : Word A, L (x ++ copies n y ++ z) ↔ L (x ++ copies (n+1) y ++ z)

theorem StableAt.up {L : Lang A} {n m : Nat} (h : StableAt L n)
    (hm : n ≤ m) : StableAt L m := by
  intro x y z
  have merge (i j : Nat) (e : i + (m-n) = j) :
      x ++ copies i y ++ (copies (m-n) y ++ z) = x ++ copies j y ++ z := by
    rw [← e, copies_add]
    simp only [List.append_assoc]
  rw [← merge n m (by omega), ← merge (n+1) (m+1) (by omega)]
  exact h x y (copies (m-n) y ++ z)

theorem singleton (u : Word A) : Aperiodic (fun w => w = u) := by
  refine ⟨u.length + 1, ?_⟩
  intro x y z
  cases y with
  | nil => simp
  | cons a y =>
    have longer (j : Nat) (hj : u.length < j) :
        x ++ copies j (a :: y) ++ z ≠ u := by
      intro eq
      have lengths := congrArg List.length eq
      have bound := le_copies_length j (List.cons_ne_nil a y)
      simp only [List.length_append] at lengths
      omega
    constructor <;> intro h <;> exact (longer _ (by omega) h).elim

theorem sum {L R : Lang A} (hL : Aperiodic L) (hR : Aperiodic R) :
    Aperiodic (either L R) := by
  obtain ⟨n, hn⟩ : ∃ n, StableAt L n := hL
  obtain ⟨m, hm⟩ : ∃ m, StableAt R m := hR
  refine ⟨max n m, fun x y z => ?_⟩
  exact or_congr (hn.up (Nat.le_max_left n m) x y z)
    (hm.up (Nat.le_max_right n m) x y z)

theorem compl {L : Lang A} (hL : Aperiodic L) : Aperiodic (neg L) := by
  obtain ⟨n, hn⟩ := hL
  exact ⟨n, fun x y z => not_congr (hn x y z)⟩

/-- A cut in `p ++ q` leaves `p` in the left factor or `q` in the right
factor. Use whichever replacement lies entirely in one factor. -/
private theorem join_replace {L R : Lang A} {p p' q q' : Word A}
    (left : ∀ t, L (p ++ t) → L (p' ++ t))
    (right : ∀ t, R (t ++ q) → R (t ++ q'))
    (target : p' ++ q = p ++ q') :
    join L R (p ++ q) → join L R (p' ++ q) := by
  rintro ⟨u, v, hu, hv, split⟩
  rcases List.append_eq_append_iff.mp split with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact ⟨p' ++ t, v, left t hu, hv, (List.append_assoc p' t v).symm⟩
  · exact ⟨u, t ++ q', hu, right t hv, target.trans (List.append_assoc u t q')⟩

theorem cat {L R : Lang A} (hL : Aperiodic L) (hR : Aperiodic R) :
    Aperiodic (join L R) := by
  obtain ⟨n, hn⟩ : ∃ n, StableAt L n := hL
  obtain ⟨m, hm⟩ : ∃ m, StableAt R m := hR
  refine ⟨n + m + 1, fun x y z => ?_⟩
  let p i := x ++ copies i y
  let q j := copies j y ++ z
  have assemble (i j : Nat) : p i ++ q j = x ++ copies (i+j) y ++ z := by
    rw [copies_add]
    simp only [p, q, List.append_assoc]
  have transfer (i j k l : Nat)
      (left : ∀ t, L (p i ++ t) → L (p k ++ t))
      (right : ∀ t, R (t ++ q j) → R (t ++ q l))
      (count : k + j = i + l) :
      join L R (x ++ copies (i+j) y ++ z) →
        join L R (x ++ copies (k+j) y ++ z) := by
    rw [← assemble i j, ← assemble k j]
    exact join_replace left right (by rw [assemble, assemble, count])
  have leftStep (t : Word A) : L (p n ++ t) ↔ L (p (n+1) ++ t) := hn x y t
  have rightStep (j : Nat) (hj : m ≤ j) (t : Word A) :
      R (t ++ q j) ↔ R (t ++ q (j+1)) := by
    simpa only [q, List.append_assoc] using hm.up hj t y z
  have lowerCount : n + (m+1) = n + m + 1 := by omega
  have upperCount : (n+1) + (m+1) = n + m + 1 + 1 := by omega
  constructor
  · simpa only [lowerCount, upperCount] using
      transfer n (m+1) (n+1) (m+2) (fun t => (leftStep t).mp)
        (fun t => (rightStep (m+1) (by omega) t).mp) (by omega)
  · simpa only [lowerCount, upperCount] using
      transfer (n+1) (m+1) n m (fun t => (leftStep t).mpr)
        (fun t => (rightStep m (Nat.le_refl m) t).mpr) (by omega)

end Aperiodic

theorem starFree_aperiodic {A : Type} {L : Lang A} (h : AtMost 0 L) : Aperiodic L := by
  obtain ⟨e, he, rfl⟩ := h
  induction e with
  | empty => exact ⟨0, by intros; rfl⟩
  | eps => exact Aperiodic.singleton []
  | atom a => exact Aperiodic.singleton [a]
  | sum e f ih jh =>
    change max e.height f.height ≤ 0 at he
    exact Aperiodic.sum (ih (by omega)) (jh (by omega))
  | cat e f ih jh =>
    change max e.height f.height ≤ 0 at he
    exact Aperiodic.cat (ih (by omega)) (jh (by omega))
  | compl e ih => exact Aperiodic.compl (ih he)
  | star e _ =>
    change e.height + 1 ≤ 0 at he
    omega

end GSH
