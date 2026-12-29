module

public import GSH.Aperiodic.SFDecode

@[expose] public section

/-!
Aperiodic recognition implies generalized star height zero. The outer
induction reduces the monoid to a local divisor. The inner induction
removes a letter from the allowed alphabet, keeping the ambient alphabet
of the star-free expressions unchanged.
-/

set_option autoImplicit false
namespace GSH.SF

variable {A M : Type} {D : Monoid M}
variable (F : D.Hom A) (B : List A) (c : A) (ms : List M)

/-- Prefix, first separator, coded complete blocks, terminal incomplete block. -/
def sectionAt (x : M) (y : D.Center (F.read [c])) (z : M) : Lang A :=
  join (fiber F B x) (join (fun w => w = [c])
    (join (decode F B c (fiber (D.localMap (F.read [c])) ms y)) (fiber F B z)))

theorem divide (enum : ∀ x, x ∈ ms) (m : M) :
    fiber F (c :: B) m = either (fiber F B m) (fun w =>
      ∃ x y z, D.mul (D.mul x y.val) z = m ∧ sectionAt F B c ms x y z w) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨bw, fw⟩
    obtain ⟨u, t, xs, code, bt, rfl⟩ := Code.factor F bw
    cases code with
    | nil => exact .inl ⟨bt, fw⟩
    | @cons u v xs bu k =>
      right
      refine ⟨F.read u, (D.localMap (F.read [c])).read xs, F.read t, ?_,
        u, c :: (v ++ t), ⟨bu, rfl⟩, ⟨[c], v ++ t, rfl,
          ⟨v, t, ⟨xs, k, ⟨fun a _ => enum a, rfl⟩⟩, ⟨bt, rfl⟩, rfl⟩, rfl⟩, by simp⟩
      rw [← k.value, ← F.append, ← F.append]
      exact fw
  · rintro (⟨b, f⟩ | ⟨x, y, z, eq, u, _, ⟨bu, rfl⟩,
      ⟨_, _, rfl, ⟨v, t, ⟨xs, k, _, rfl⟩, ⟨bt, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨over_extend b c, f⟩
    · constructor
      · change over (c :: B) (u ++ c :: (v ++ t))
        exact over_append.mpr ⟨over_extend bu c, over_cons.mpr
          ⟨List.mem_cons_self, over_append.mpr ⟨k.support, over_extend bt c⟩⟩⟩
      · rw [← k.value, ← F.append, ← F.append] at eq
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using eq

theorem combine (ha : Listed A) (enum : ∀ x, x ∈ ms) (hc : c ∉ B)
    (blocks : ∀ x, AtMost 0 (fiber F B x))
    (small : Listed (D.Center (F.read [c])))
    (localSF : ∀ y, AtMost 0 (fiber (D.localMap (F.read [c])) ms y))
    (m : M) : AtMost 0 (fiber F (c :: B) m) := by
  rw [divide F B c ms enum m]
  apply (blocks m).sum
  refine AtMost.union ⟨ms, enum⟩ _ (fun x => ?_)
  refine AtMost.union small _ (fun y => ?_)
  refine AtMost.union ⟨ms, enum⟩ _ (fun z => ?_)
  exact guard _ ((blocks x).cat ((AtMost.singleton [c]).cat
    ((decode_starFree F B c ha hc blocks (localSF y)).cat (blocks z))))

theorem trivial_fiber (ha : Listed A) (h : ∀ a ∈ B, F.read [a] = D.one) (m : M) :
    AtMost 0 (fiber F B m) := by
  have one : ∀ w, over B w → F.read w = D.one := by
    intro w
    induction w with
    | nil => exact fun _ => F.nil
    | cons a w ih =>
      intro b
      have ⟨p, q⟩ := over_cons.mp b
      change F.read ([a] ++ w) = _
      rw [F.append, h a p, D.left, ih q]
  have e : fiber F B m = (fun w => D.one = m ∧ over B w) := by
    apply GSH.ext
    intro w
    exact ⟨fun t => ⟨(one w t.1).symm.trans t.2, t.1⟩,
      fun t => ⟨t.2, (one w t.2).trans t.1⟩⟩
  rw [e]
  exact guard _ (over_starFree ha B)

private theorem allFibers (k : Nat) :
    ∀ (M : Type) (D : Monoid M) (ms : List M), ms.length = k → (∀ x, x ∈ ms) →
      D.Stable → ∀ (A : Type) (F : D.Hom A), Listed A →
      ∀ (C : List A) (m : M), AtMost 0 (fiber F C m) := by
  classical
  induction k using Nat.strongRecOn with
  | ind k outer =>
    intro M D ms size enum stable A F ha
    suffices sorts : ∀ n (C : List A), C.length = n → ∀ m, AtMost 0 (fiber F C m) from
      fun C => sorts C.length C rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n inner =>
      intro C length m
      by_cases all : ∀ a ∈ C, F.read [a] = D.one
      · exact trivial_fiber F C ha all m
      simp only [Classical.not_forall] at all
      obtain ⟨c, occurs, nonunit⟩ := all
      let B := C.filter (fun a => decide (a ≠ c))
      have shorter : B.length < n := by
        rw [← length]
        exact filtered_shorter occurs (by simp)
      have fresh : c ∉ B := by simp [B]
      have same : fiber F C m = fiber F (c :: B) m := by
        have letters : ∀ a, a ∈ C ↔ a ∈ c :: B := by
          intro a
          by_cases e : a = c
          · simp [e, occurs]
          · simp [B, e]
        apply GSH.ext
        intro w
        simp only [fiber, over, ← letters]
      obtain ⟨t, smaller, complete⟩ := D.divisor_smaller stable nonunit enum
      rw [same]
      exact combine F B c ms ha enum fresh (inner _ shorter B rfl) ⟨t, complete⟩
        (outer _ (by omega) _ (D.divisor _) t rfl complete (D.divisor_stable _ stable)
          M (D.localMap _) ⟨ms, enum⟩ ms) m

theorem Monoid.Hom.fiber_starFree (ha : Listed A) (hm : Listed M) (h : D.Stable) (m : M) :
    AtMost 0 (fun w => F.read w = m) := by
  obtain ⟨ms, enum⟩ := hm
  obtain ⟨as, full⟩ := ha
  have eq : (fun w => F.read w = m) = fiber F as m :=
    GSH.ext fun _ => ⟨fun e => ⟨fun a _ => full a, e⟩, fun e => e.2⟩
  rw [eq]
  exact allFibers _ M D ms rfl enum h A F ⟨as, full⟩ as m

/-- Every language recognized by a finite monoid with stationary powers is star-free. -/
theorem Monoid.Hom.starFree (ha : Listed A) (hm : Listed M) (h : D.Stable) (P : M → Prop) :
    AtMost 0 (fun w => P (F.read w)) := by
  have eq : (fun w => P (F.read w)) = (fun w => ∃ m, P m ∧ F.read w = m) :=
    GSH.ext fun w => ⟨fun e => ⟨_, e, rfl⟩, by rintro ⟨m, p, rfl⟩; exact p⟩
  rw [eq]
  exact AtMost.union hm _ (fun m => guard _ (F.fiber_starFree ha hm h m))

end GSH.SF
