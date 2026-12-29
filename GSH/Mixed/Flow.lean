module

public import GSH.Mixed.HotBound

@[expose] public section

/-!
Local two-sided test at a gap, entered with a bounded origin.
A successful application ends the current episode. The next
episode on the same segment starts with an empty local prefix
and a new origin. Never use a run-dependent tape symbol.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

structure Stroke (Q I V : Type) where
  fresh : Option Q
  fields : I
  charge : V

structure Round (A Q I V : Type) where
  start : Q
  step : Q → List A → List A → Stroke Q I V

structure Trace (A Q I V : Type) where
  entry : Q
  used : List A
  recent : Option (Stroke Q I V)

namespace Round

variable {A Q I V : Type} (D : Round A Q I V)
variable {p x y z : List A}

def initial : Trace A Q I V := ⟨D.start,[],none⟩

def tick (b : Trace A Q I V) (a : A) (t : List A) : Trace A Q I V :=
  let now := b.used++[a]
  let e := D.step b.entry now t
  match e.fresh with
  | none => ⟨b.entry,now,some e⟩
  | some q => ⟨q,[],some e⟩

def advance (h : List A → Trace A Q I V) (a : A) (t : List A) :=
  D.tick (h (a::t)) a t

def scan (x : List A) : List A → Trace A Q I V :=
  x.foldl D.advance (fun _ => D.initial)

@[simp] theorem scan_nil (y : List A) : D.scan [] y=D.initial := rfl

theorem scan_one (x : List A) (a : A) (y : List A) :
    D.scan (x++[a]) y=D.tick (D.scan x (a::y)) a y := by
  unfold scan
  rw [List.foldl_append]
  rfl

def answer (x y : List A) := (D.scan x y).recent

def Opens (p t : List A) (q : Q) :=
  (D.scan p t).entry=q ∧ (D.scan p t).used=[]

theorem begins (t : List A) : D.Opens [] t D.start := ⟨rfl,rfl⟩

/-- No new beginning on the word x, with residual t.
No statement about later applications is requested. -/
def Stable (q : Q) (x t : List A) :=
  ∀ l r, x=l++r → l≠[] → (D.step q l (r++t)).fresh=none

variable {D} {q : Q}

theorem Stable.prefix (h : D.Stable q x y) (t : x=p++z) :
    D.Stable q p (z++y) := by
  intro l r e ne
  rw [←List.append_assoc]
  exact h l (r++z) (by rw [t,e,List.append_assoc]) ne

theorem Stable.before {a : A} (h : D.Stable q (x++[a]) y) :
    D.Stable q x (a::y) :=
  h.prefix rfl

theorem Stable.endHere (h : D.Stable q x y) (n : x≠[]) : (D.step q x y).fresh=none :=
  h x [] (List.append_nil _).symm n

theorem snoc {P : List A → Prop} (x : List A) (nil : P [])
    (append_singleton : ∀ y a, P y → P (y++[a])) : P x := by
  rw [←List.reverse_reverse x]
  generalize x.reverse=z
  induction z with
  | nil => exact nil
  | cons a z ih => rw [List.reverse_cons]; exact append_singleton _ a ih

theorem Stable.all (h : D.Stable q x y) (ok : D.Opens p (x++y) q) :
    (D.scan (p++x) y).entry=q ∧ (D.scan (p++x) y).used=x := by
  induction x using snoc generalizing y with
  | nil => simpa only [Opens,List.nil_append,List.append_nil] using ok
  | append_singleton x a ih =>
    have b : D.Opens p (x++(a::y)) q := by simpa only [List.append_assoc,List.singleton_append] using ok
    obtain ⟨l,r⟩ := ih h.before b
    rw [←List.append_assoc,D.scan_one]
    simp only [tick,l,r,h.endHere (by simp)]
    exact ⟨trivial,trivial⟩

theorem judged {a : A} (h : D.Stable q x (a::y))
    (ok : D.Opens p ((x++[a])++y) q) :
    D.answer (p++(x++[a])) y=some (D.step q (x++[a]) y) ∧
    ∀ u, (D.step q (x++[a]) y).fresh=some u → D.Opens (p++(x++[a])) y u := by
  rw [List.append_assoc] at ok
  obtain ⟨l,r⟩ := h.all ok
  rw [←List.append_assoc]
  simp only [answer,Opens,scan_one,tick,l,r]
  cases k : (D.step q (x++[a]) y).fresh <;> simp

end Round
end
end GSH.Mixed.Cold
