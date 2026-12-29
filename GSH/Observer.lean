module

public import GSH.Factors

@[expose] public section

/-!
We work directly with a finite set Q of states. A multiplier can be *any*
map Q → Q, including a constant map. A word can be projected to a list of
these maps interspersed with additive corrections. The list may depend on
the whole word, but the same list is used for the two entering observers.
-/

set_option autoImplicit false

namespace GSH

variable {α β Q R : Type}

theorem noRepeats (h : Listed Q) :
    ∃ l : List Q, l.Nodup ∧ ∀ a, a ∈ l := by
  classical
  obtain ⟨l, hl⟩ := h
  have reduce : ∀ z : List Q, ∃ l : List Q, l.Nodup ∧ ∀ a ∈ z, a ∈ l := by
    intro z
    induction z with
    | nil => exact ⟨[], .nil, by simp⟩
    | cons a z ih =>
      obtain ⟨l, hn, sub⟩ := ih
      by_cases ha : a ∈ l
      · exact ⟨l, hn, by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | k
          · exact ha
          · exact sub t k⟩
      · exact ⟨a :: l, List.nodup_cons.mpr ⟨ha, hn⟩, by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | k
          · exact List.mem_cons_self
          · exact .tail _ (sub t k)⟩
  obtain ⟨t, hn, ne⟩ := reduce l
  exact ⟨t, hn, fun a => ne a (hl a)⟩

theorem Listed.arrows (ha : Listed α) (hb : Listed β) (b : β) :
    Listed (α → β) := by
  classical
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have h : ∀ z : List α, ∃ l : List (α → β),
      ∀ f : α → β, ∃ g ∈ l, ∀ a ∈ z, g a = f a := by
    intro z
    induction z with
    | nil => exact ⟨[fun _ => b], fun _ => ⟨_, List.mem_cons_self, by simp⟩⟩
    | cons a z ih =>
      obtain ⟨l, hl⟩ := ih
      let extend := fun (v : β) (g : α → β) x => if x = a then v else g x
      refine ⟨t.flatMap (fun v => l.map (extend v)), ?_⟩
      intro f
      obtain ⟨g, hg, he⟩ := hl f
      refine ⟨extend (f a) g, List.mem_flatMap.mpr
        ⟨f a, ht _, List.mem_map.mpr ⟨g,hg,rfl⟩⟩, ?_⟩
      intro x hx
      by_cases e : x = a
      · simp [extend, e]
      · exact (ite_eq_right e).trans (he _ ((List.mem_cons.mp hx).resolve_left e))
  obtain ⟨l, h⟩ := h s
  refine ⟨l, ?_⟩
  intro f
  obtain ⟨g, hg, he⟩ := h f
  have eq : g = f := funext fun a => he a (hs a)
  rwa [← eq]

abbrev Obs (Q : Type) := Q → Bool

theorem observers_listed (h : Listed Q) : Listed (Obs Q) := by
  apply h.arrows _ false
  exact ⟨[true,false], by intro a; cases a <;> simp⟩

def plus (x y : Obs Q) : Obs Q := fun q => (x q) ^^ (y q)

def zero : Obs Q := fun _ => false

variable [DecidableEq Q]

def basis (q : Q) : Obs Q := fun t => decide (q = t)

theorem unique_basis {x : Obs Q} {q r : Q} (h : plus x (basis q) = plus x (basis r)) :
    q = r := by
  have p := congrFun h q
  have t : basis q q = basis r q := Bool.xor_right_inj.mp p
  simp [basis] at t
  exact t.symm

/-- Push a Boolean vector along a map. Multiple preimages are added by XOR. -/
def push (f : Q → Q) (x : Obs Q) : List Q → Obs Q
  | [] => zero
  | a :: l => fun b => ((x a) && decide (f a = b)) ^^ (push f x l b)

theorem push_add (f : Q → Q) (x y : Obs Q) (l : List Q) :
    push f (plus x y) l = plus (push f x l) (push f y l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext b
    simp only [push, ih, plus]
    cases x a <;> cases y a <;> cases decide (f a = b) <;>
      cases push f x l b <;> cases push f y l b <;> rfl

theorem push_basis (f : Q → Q) (q : Q) {l : List Q} (hn : l.Nodup) :
    push f (basis q) l = if q ∈ l then basis (f q) else zero := by
  induction l with
  | nil => simp [push]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    funext b
    by_cases e : q = a
    · subst a
      simp [push, ih hl, basis, ha, zero]
    · simp [push, ih hl, basis, e]

structure Op (Q : Type) where
  move : Q → Q
  shift : Obs Q

def Op.apply (a : Op Q) (l : List Q) (x : Obs Q) : Obs Q :=
  plus (push a.move x l) a.shift

theorem Op.diff (a : Op Q) {l : List Q} (hn : l.Nodup) (hl : ∀ q, q ∈ l)
    (x : Obs Q) (q : Q) :
    a.apply l (plus x (basis q)) = plus (a.apply l x) (basis (a.move q)) := by
  unfold Op.apply
  rw [push_add, push_basis a.move q hn, ite_eq_left (hl q)]
  funext b
  simp only [plus]
  cases push a.move x l b <;> cases basis (a.move q) b <;> cases a.shift b <;> rfl

def track (s : List (Op Q)) (q : Q) : Q := s.foldl (fun t a => a.move t) q

def observe (l : List Q) (s : List (Op Q)) (x : Obs Q) : Obs Q :=
  s.foldl (fun v a => a.apply l v) x

theorem trace_difference {l : List Q} (hn : l.Nodup) (hl : ∀ q, q ∈ l)
    (s : List (Op Q)) (x : Obs Q) (q : Q) :
    observe l s (plus x (basis q)) = plus (observe l s x) (basis (track s q)) := by
  induction s generalizing x q with
  | nil => rfl
  | cons a s ih =>
    change observe l s (a.apply l (plus x (basis q))) =
        plus (observe l s (a.apply l x)) (basis (track s (a.move q)))
    rw [a.diff hn hl, ih]

structure Machine (α Q : Type) where
  update : Q → α → Q
  start : Q
  accepts : Q → Prop

def Machine.run (C : Machine α Q) (w : Word α) : Q := w.foldl C.update C.start

def Machine.lang (C : Machine α Q) : Lang α := fun w => C.accepts (C.run w)

variable (C : Machine α Q) (S : System α (Obs Q) R)

/-- This hypothesis covers the multiplier identity and observer-independence
of the shifts. No associativity of an auxiliary product is assumed in Lean. -/
def Projects (l : List Q) : Prop :=
  ∀ w, ∃ s : List (Op Q), track s C.start = C.run w ∧
    ∀ x, S.value (.inl x) w = observe l s x

theorem output_difference {l : List Q} (hn : l.Nodup) (hl : ∀ q, q ∈ l)
    (p : Projects C S l) (w : Word α) :
    S.value (.inl (basis C.start)) w =
      plus (S.value (.inl zero) w) (basis (C.run w)) := by
  obtain ⟨s, hm, h⟩ := p w
  have hz : plus zero (basis C.start) = basis C.start := by
    funext q
    simp [plus, zero]
  rw [h, h, ← hm]
  exact hz ▸ trace_difference hn hl s zero C.start

end GSH
