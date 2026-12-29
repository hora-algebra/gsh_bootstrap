module

public import GSH.Pulse.Primary

@[expose] public section

/-!
One family is chosen before fixing any movement phase or its
guard contribution. Its certificate and all left data are fixed
before taking the union of right rows for that offset.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}

variable {d : Int} {Y : Physical.Late T Z D} {B : Table T C n} {R : Rule C V H M n}
  {c : Offer C V} {q : Family n}

def Sound (Y : Physical.Late T Z D) (B : Table T C n) (R : Rule C V H M n)
    (c : Offer C V) (f : Line A) (t : Int) (w : Path)
    (q : Family n) (o : Int) (a : Data M D n m) (cert : Word A) :=
  ∀ (x y u : Int) (h : Line A) (b : Path) (r : Int),
    Physical.Band F q o x → Physical.Band F q o y → Track Z h u b →
    verify Y (.ordinary q) a cert o y (cut h 0 y) →
    EqualCaps F q.h.val t u x y → Aligned f h x y 0 (30*F.N) →
    10*F.N≤r → r≤24*F.N →
    Preserves B R F c f h t u x y r w b

structure Choice (Y : Physical.Late T Z D) (B : Table T C n) (R : Rule C V H M n)
    (d : Int) (c : Offer C V) (f : Line A) (t : Int) (w : Path)
    (q : Family n) (m : Nat) where
  cert : Word A
  short : q.late=true → (cert.length:Int)<(F.lev (q.h.val+1)).d
  sm : SmallBefore F w q.h.val
  allSmall : q.late=false → SmallBefore F w n
  far : q.late=true → (F.lev (q.h.val+1)).B≤3*(w (q.h.val+1)).raw
  split : D
  rows : Int → Rows M n m
  contain : ∀ o x, Physical.Band F q o x → fullRows T Z d (rows o) (shift f x) (t-x)
  supply : ∀ o x (a : Data M D n m), Physical.Band F q o x →
    a.front=tape (block T f) w n → a.bit=(w q.h.val).bit → a.split=split →
    verify Y (.ordinary q) a cert o x (cut f 0 x)
  sound : ∀ o (a : Data M D n m),
    a.front=tape (block T f) w n → a.bit=(w q.h.val).bit → a.split=split →
    Sound Y B R c f t w q o a cert

theorem fill (T : Action A M V) (p : Track Z f t w)
    (s : SmallBefore F w q.h.val)
    (a : Physical.Band F q o x)
    (e : cut h 0 x=cut f 0 x) (run : Track Z h u b) :
    SmallBefore F b q.h.val ∧
    PriorOK T q.h.val b h (tape (block T f) w n) (w q.h.val).bit := by
  have := a.cut_in
  exact small_fixed p run (by omega) s
    (fun i lo hi => same_of_cut e.symm i lo (by omega)) T

def gather (T : Action A M V) (l : List (Letters M)) (all : ∀ x, x∈l)
    (d : Int) (p : Track Z f t w) (q : Family n)
    (far : q.late=true → (F.lev (q.h.val+1)).B≤3*(w (q.h.val+1)).raw)
    (o : Int) : Rows M n l.length :=
  ⟨Physical.Together T Z d q o f t,Physical.rows T Z d l all q o p far⟩

theorem select (Y : Physical.Late T Z D) (seed : D) (d : Int)
    (l : List (Letters M)) (all : ∀ x, x∈l)
    (ready : Ready B (budget l.length)) (guard : Controlled R (budget l.length))
    (p : Track Z f t w) (c : Offer C V) :
    ∃ q, Nonempty (Choice Y B R d c f t w q l.length) := by
  obtain ⟨j,s⟩ := Trial.stop_exists
    (fun i => (F.lev (i+1)).B≤3*(w (i+1)).raw) (Nat.zero_le n)
  have prev : SmallBefore F w j :=
    fun i u => Int.lt_of_not_ge (s.none i (Nat.zero_le _) u)
  by_cases last : j=n
  · subst j
    obtain ⟨q,atA,_,ok⟩ := ordinary ready R guard p prev c
    have sm : SmallBefore F w q.h.val := fun i hi => prev i (by omega)
    have far : q.late=true → (F.lev (q.h.val+1)).B≤3*(w (q.h.val+1)).raw := by
      simp [atA]
    refine ⟨q,⟨⟨[],fun e => by simp [atA] at e,sm,fun _ => prev,far,seed,gather T l all d p q far,
      fun o x band s r h => ⟨x,band,h⟩,?_,?_⟩⟩⟩
    · intro o x a band fr bt _
      refine ⟨?_,by simp [atA]⟩
      rw [fr,bt]
      exact fun _ _ _ e run => fill T p sm band e run
    intro o a fr bt _ x y u h b r left right run v caps align _ hi
    change (_ ∧ _) at v
    obtain ⟨sa,prior⟩ := v.1 h u b rfl run
    rw [fr,bt] at prior
    have off := left.1 atA
    rw [off] at left right
    exact ok left right run sa prior caps align (by have := F.positive;omega)
  have l₀ := s.untilEnd
  let q : Family n := ⟨⟨j,by omega⟩,true⟩
  have far : q.late=true → (F.lev (q.h.val+1)).B≤3*(w (q.h.val+1)).raw :=
    fun _ => s.endOrMem.resolve_left last
  obtain ⟨cert,split,short,body⟩ := Y.supply (j:=q) rfl p prev (far rfl)
  refine ⟨q,⟨⟨cert,fun _ => short,prev,fun e => by simp [q] at e,far,split,gather T l all d p q far,
    fun o x band s r h => ⟨x,band,h⟩,?_,?_⟩⟩⟩
  · intro o x a band fr bt sp
    simp only [verify,fr,bt,sp]
    exact ⟨fun _ _ _ e run => fill T p prev band e run,fun _ => (body o x band).1⟩
  intro o a fr bt sp x y u h b r left right run v caps align lo hi
  simp only [verify,sp] at v
  obtain ⟨prior,_⟩ := v.1 h u b rfl run
  obtain ⟨e,g,raw⟩ := (body o x left).2 h u y b r right run (v.2 rfl) caps align lo hi
  have same := flags_eq prev prior caps raw
  exact .inl ⟨by rw [actual,actual,e,same],g.symm⟩

namespace Choice
variable (a : Choice Y B R d c f t w q m)

def data (o : Int) : Data M D n m :=
  ⟨tape (block T f) w n,(w q.h.val).bit,a.rows o,a.split,⟨none,tape (block T f) w n⟩⟩

theorem left (e : Physical.Band F q o x) :
    verify Y (.ordinary q) (a.data o) a.cert o x (cut f 0 x) :=
  a.supply _ _ _ e rfl rfl rfl

theorem safe (o : Int) : Sound Y B R c f t w q o (a.data o) a.cert :=
  a.sound _ _ rfl rfl rfl

end Choice
end
end GSH.Pulse
