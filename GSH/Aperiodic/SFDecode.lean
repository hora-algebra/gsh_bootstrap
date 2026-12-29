module

public import GSH.Aperiodic.SFCode

@[expose] public section

/-!
Lifting star-free expressions through the complete-block coding.
-/

set_option autoImplicit false
namespace GSH.SF

variable {A M : Type} {D : Monoid M} (F : D.Hom A) (B : List A) (c : A)

theorem domain (ha : Listed A) : AtMost 0 (fun w => ∃ xs, Code F B c w xs) := by
  have e : (fun w => ∃ xs, Code F B c w xs) =
      either (fun w => w = []) (join (over (c :: B)) (fun w => w = [c])) := by
    apply GSH.ext
    intro w
    constructor
    · rintro ⟨xs, h⟩
      rcases h.last with rfl | ⟨u, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨u, [c], (over_append.mp h.support).1, rfl, rfl⟩
    · rintro (rfl | ⟨z, r, b, rfl, rfl⟩)
      · exact ⟨[], .nil⟩
      obtain ⟨u, v, xs, h, a, rfl⟩ := Code.factor F b
      rw [List.append_assoc]
      exact ⟨xs ++ [F.read v], h.append (.cons a .nil)⟩
  rw [e]
  exact (AtMost.singleton []).sum ((over_starFree ha _).cat (AtMost.singleton _))

theorem decode_empty :
    decode F B c (fun _ => False) = (fun _ => False) :=
  GSH.ext fun _ => by simp [decode]

theorem decode_eps :
    decode F B c (fun xs => xs = []) = (fun w => w = []) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨xs, h, rfl⟩
    cases h
    rfl
  · rintro rfl
    exact ⟨[], .nil, rfl⟩

theorem decode_atom (x : M) :
    decode F B c (fun xs => xs = [x]) =
      join (fiber F B x) (fun w => w = [c]) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨xs, h, rfl⟩
    cases h with
    | cons b t =>
      cases t
      exact ⟨_, _, ⟨b, rfl⟩, rfl, rfl⟩
  · rintro ⟨u, v, ⟨b, rfl⟩, rfl, rfl⟩
    exact ⟨_, .cons b .nil, rfl⟩

theorem decode_sum (P Q : Lang M) :
    decode F B c (either P Q) = either (decode F B c P) (decode F B c Q) :=
  GSH.ext fun _ => by simp [decode, either, and_or_left, exists_or]

theorem decode_join (P Q : Lang M) :
    decode F B c (join P Q) = join (decode F B c P) (decode F B c Q) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨zs, h, xs, ys, p, q, rfl⟩
    obtain ⟨l, r, a, b, rfl⟩ := h.split
    exact ⟨l, r, ⟨xs, a, p⟩, ⟨ys, b, q⟩, rfl⟩
  · rintro ⟨l, r, ⟨xs, a, p⟩, ⟨ys, b, q⟩, rfl⟩
    exact ⟨_, a.append b, xs, ys, p, q, rfl⟩

theorem decode_neg (hc : c ∉ B) (P : Lang M) :
    decode F B c (neg P) =
      both (fun w => ∃ xs, Code F B c w xs) (neg (decode F B c P)) := by
  apply GSH.ext
  intro w
  constructor
  · rintro ⟨xs, a, out⟩
    refine ⟨⟨xs, a⟩, ?_⟩
    rintro ⟨ys, b, yes⟩
    exact out ((Code.unique hc b a rfl) ▸ yes)
  · rintro ⟨⟨xs, a⟩, out⟩
    exact ⟨xs, a, fun yes => out ⟨xs, a, yes⟩⟩

theorem decode_starFree (ha : Listed A) (hc : c ∉ B)
    (blocks : ∀ m, AtMost 0 (fiber F B m)) {L : Lang M}
    (h : AtMost 0 L) : AtMost 0 (decode F B c L) := by
  obtain ⟨e, low, rfl⟩ := h
  induction e with
  | empty =>
    rw [Expr.eval, decode_empty]
    exact AtMost.empty
  | eps =>
    rw [Expr.eval, decode_eps]
    exact AtMost.singleton _
  | atom x =>
    rw [Expr.eval, decode_atom]
    exact (blocks x).cat (AtMost.singleton _)
  | sum e f ih jh =>
    rw [Expr.eval, decode_sum]
    rw [Expr.height] at low
    exact (ih (by omega)).sum (jh (by omega))
  | cat e f ih jh =>
    rw [Expr.eval, decode_join]
    rw [Expr.height] at low
    exact (ih (by omega)).cat (jh (by omega))
  | compl e ih =>
    rw [Expr.eval, decode_neg F B c hc]
    exact (domain F B c ha).inter (ih low).compl
  | star e _ =>
    rw [Expr.height] at low
    omega

end GSH.SF
