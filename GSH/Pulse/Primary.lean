module

public import GSH.Pulse.Budget

@[expose] public section

/-!
Projected information available even in a fine label. The row budget
is fixed from the local alphabet, independently of the number of trial
levels and independently of the displacement scales chosen later.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}

open GSH.Stages (listed_pi listed_inj)

abbrev Rows (M : Type) (n m : Nat) :=
  {r : ∀ j : Family n, Piece M j → Prop // ∀ j, GSH.Small (WideRows.limit m) (r j)}

structure Data (M D : Type) (n m : Nat) where
  front : High.Vector M n
  bit : Bool
  rows : Rows M n m
  split : D
  query : Query M n

theorem listRows (hm : Listed M) (n m : Nat) : Listed (Rows M n m) := by
  have idx (j : Family n) : Listed {i : Fin n // j.h.val<i.val} :=
    listed_inj (Listed.fin n) (fun p => p.val) (fun _ _ h => Subtype.ext h)
  have all (j : Family n) : Listed (Piece M j) :=
    listed_pi (idx j) (fun _ => hm.prod listBool)
  exact listed_inj (listed_pi (listFamily n) (fun j => listed_pi (all j) (fun _ => listProp)))
    Subtype.val (fun _ _ h => Subtype.ext h)

theorem listData (hm : Listed M) (hd : Listed D) (n m : Nat) :
    Listed (Data M D n m) := by
  have vec : Listed (High.Vector M n) := listed_pi (Listed.fin _) (fun _ => hm.prod listBool)
  apply listed_inj (vec.prod (listBool.prod
      ((listRows hm n m).prod (hd.prod (Query.listed hm n)))))
    (fun p => (p.front,p.bit,p.rows,p.split,p.query))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

def Meets (j : Family n) (l r : Data M D n m) (w : High.Vector M n) :=
  (∀ i : Fin n, i.val<j.h.val → w i=l.front i) ∧ r.rows.val j (suffix w j)

def gate (j : Physical.Role n) (l r : Data M D n m)
    (w : High.Vector M n) (z : Flags n) :=
  match j with
  | .ordinary q => Meets q l r w
  | _ => l.query.fire w z

theorem few (l : List (Letters M)) (all : ∀ z, z∈l) (j : Family n)
    (a b : Data M D n l.length) :
    Small (l.length*WideRows.limit l.length) (Meets j a b) := by
  have bound := (Small.all l all).prod (b.rows.property j)
  let enc := fun (w : High.Vector M n) => (w j.h,suffix w j)
  apply bound.codes (R:=fun r w => r=enc w)
  · intro w h
    exact ⟨_,⟨trivial,h.2⟩,rfl⟩
  intro r w v _ hw hv a b
  have e' := a.symm.trans b
  simp only [enc,Prod.mk.injEq] at e'
  funext i
  rcases Nat.lt_trichotomy i.val j.h.val with lt|eq|gt
  · exact (hw.1 i lt).trans (hv.1 i lt).symm
  · rw [Fin.ext eq]
    exact e'.1
  · exact congrFun e'.2 ⟨i,gt⟩

def budget (m : Nat) : Nat := m*WideRows.limit m+3

def filter (j : Physical.Role n) (l r : Data M D n m)
    (d : Directed C V H) : Rule C V H M n :=
  fun v z => if gate j l r v z then some d else none

theorem filter_small (l : List (Letters M)) (all : ∀ z, z∈l)
    (j : Physical.Role n) (a b : Data M D n l.length) (d : Directed C V H) :
    Controlled (filter j a b d) (l.length*WideRows.limit l.length+1) := by
  have h (v z) (used : filter j a b d v z≠none) : gate j a b v z := by
    by_cases e : gate j a b v z
    · exact e
    · exact (used (ite_eq_right e)).elim
  cases j with
  | ordinary j =>
    exact (Controlled.byCenters (few l all j a b) h).mono (by omega)
  | _ => exact (Controlled.byQuery a.query h).mono (by omega)

/-- Once every word-dependent prescription has been selected, but
before it has consulted the tested tuple, the last three comparison
rules of Section 14.1 can always be composed in priority order. -/
abbrev Extra (C V H M : Type) (n : Nat) := Option (Query M n × Directed C V H)

def extra : Extra C V H M n → Rule C V H M n
  | some (q,d) => ask q d
  | none => fun _ _ => none

theorem small_extra (a : Extra C V H M n) : Controlled (extra a) 1 := by
  cases a with
  | none => exact Controlled.empty.mono (by omega)
  | some v => exact ask_bounded _ _

def arrange (p q : Extra C V H M n) (R : Rule C V H M n) :=
  prior (extra p) (prior (extra q) R)

theorem arranged {R : Rule C V H M n}
    (p q : Extra C V H M n) (h : Controlled R (m*WideRows.limit m+1)) :
    Controlled (arrange p q R) (budget m) :=
  (prior_bounded (small_extra p) (prior_bounded (small_extra q) h)).mono
    (by unfold budget;omega)

def fullRows (T : Action A M V) (Z : Markers A F) (d : Int)
    (L : Rows M n m) (h : Line A) (y : Int) :=
  ∀ s r, WideRows.May T Z d s h y r → L.val s r

def verify (Y : Physical.Late T Z D) (j : Physical.Role n)
    (a : Data M D n m) (cert : Word A) (o x : Int) (p : Word A) :=
  match j with
  | .ordinary q =>
    (∀ f t w, cut f 0 x=p → Track Z f t w →
      SmallBefore F w q.h.val ∧ PriorOK T q.h.val w f a.front a.bit) ∧
    (q.late=true → Y.check q o cert a.split p)
  | _ => sees T Z a.query p

theorem real_gate {d : Int} {l s : Data M D n m} {Y : Physical.Late T Z D}
    {cert : Word A} {j : Physical.Role n}
    (a : verify Y j l cert o x (cut f 0 x)) (e : 0≤x)
    (range : ∀ q, j=.ordinary q → Physical.Band F q o x)
    (p : Track Z f t w) (right : fullRows T Z d s.rows h y)
    (same : Same 0 (30*F.N) (shift f x) h)
    (near : Physical.Near F.N d x y t) :
    gate j l s (tape (block T f) w n) (flags F t w) := by
  have b (check : sees T Z l.query (cut f 0 x)) :=
    check.2 f t w (by rw [cut_len];congr 1;omega) p
  cases j with
  | ordinary q =>
    simp only [verify] at a
    exact ⟨(a.1 _ _ _ rfl p).2.1,right _ _
      (Physical.realized T (range q rfl) p near same)⟩
  | _ => exact b a

end
end GSH.Pulse
