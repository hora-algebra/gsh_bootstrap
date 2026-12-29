module

public import GSH.High.Signals

@[expose] public section

/-!
Pick a primary, including one common collection of rows over a
whole band, before asking the integer layout for the actual tag.
The right test is allowed to quantify over all compatible left
contexts. We check its safety by translating their trajectories.
-/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}

variable {D : Type} {m : Nat} {T : Action A M V} {j₀ : Family n}

def Verify (Y : Late T Z D) (j : Family n) (E : Primary M V D n m)
    (cert : Word A) (x : Int) (p : Word A) :=
  (∀ f t w, cut f 0 x=p → Track Z f t w →
    PriorOK T j.h.val w f E.front E.bit) ∧
  (j.late=true → Y.check j cert E.split p)

noncomputable def result (B : Table T n) (R : Report M V D n m) (f : Line A) (w : Path) (endAt : Int) :=
  signal B R (tape (block T f) w n) (last (block T f) endAt w n)

structure Candidate (Y : Late T Z D) (B : Table T n) (R : Report M V D n m)
    (f : Line A) (t : Int) (w : Path) (c : Claim M V) (tail : Bool) where
  j : Family n
  E : Primary M V D n m
  cert : Word A
  name : E.claim=c
  mode : E.tail=tail
  short : j.late=true → (cert.length:Int)<(F.lev (j.h.val+1)).d
  rows : ∀ s r, Together T Z j f t s r → E.rows.val s r
  left : ∀ x, F.band j x → Verify Y j E cert x (cut f 0 x)
  safe : ∀ (x y u : Int) (h : Line A) (b : Path) (r : Int),
    F.band j x → F.band j y → Track Z h u b → Verify Y j E cert y (cut h 0 y) →
    EqualCaps F j.h.val t u x y → Aligned f h x y 0 (30*F.N) →
    10*F.N≤r → r≤25*F.N →
    result B R h b (y+r)=result B R f w (x+r) ∨
      Direct T c c (result B R h b (y+r))

theorem verify_prior (T : Action A M V)
    (src : Track Z f t w) (sm : SmallBefore F w j₀.h.val) (cut₀ : F.band j₀ x)
    (eq : cut h 0 x=cut f 0 x) (other : Track Z h u b) :
    PriorOK T j₀.h.val b h (tape (block T f) w n) (w j₀.h.val).bit := by
  have := F.cut_in cut₀
  have agree : Same 0 (F.lev j₀.h.val).M f h :=
    fun i lo hi => same_of_cut eq.symm i lo (by omega)
  exact (small_fixed src other (Nat.le_of_lt j₀.h.isLt) sm agree T).2

theorem earlyCandidate (Y : Late T Z D) (B : Table T n) (R : Report M V D n m)
    (rows : RowsBound T Z m) (d : D) (ready : Ready B m)
    (src : Track Z f t w) (sm : SmallBefore F w n) (c : Claim M V) (tail : Bool) :
    Nonempty (Candidate Y B R f t w c tail) := by
  obtain ⟨j,lt,win⟩ := ready R (block T f) _ w src.valid c
  let ja : Family n := ⟨⟨j,by omega⟩,false⟩
  have pure : Pure F ja f := fun h => by cases h
  let E : Primary M V D n m :=
    ⟨c,tail,tape (block T f) w n,(w j).bit,⟨_,rows ja f t pure⟩,d⟩
  have prev : SmallBefore F w ja.h.val := fun i hi => sm i (by
    have l : ja.h.val=j := rfl
    omega)
  refine ⟨⟨ja,E,[],rfl,rfl,(fun h => by cases h),fun _ _ h => h,?_,?_⟩⟩
  · intro x range
    exact ⟨fun _ _ _ h run => verify_prior T src prev range h run,fun h => by cases h⟩
  · intro x y u h b r xb yb track check caps align _ hi
    have p := check.1 h u b rfl track
    exact win _ _ _ _ (early_replay track xb yb rfl p caps align hi)


theorem chooseCandidate (Y : Late T Z D) (B : Table T n) (R : Report M V D n m)
    (rows : RowsBound T Z m) (d : D) (ready : Ready B m)
    (src : Track Z f t w) (c : Claim M V) (tail : Bool) :
    Nonempty (Candidate Y B R f t w c tail) := by
  obtain ⟨j,s⟩ := Trial.stop_exists
    (fun i => (F.lev (i+1)).B≤3*(w (i+1)).raw) (Nat.zero_le n)
  have prev : SmallBefore F w j :=
    fun i u => Int.lt_of_not_ge (s.none i (Nat.zero_le _) u)
  by_cases last : j=n
  · subst j
    exact earlyCandidate Y B R rows d ready src prev c tail
  have l := s.untilEnd
  let jp : Family n := ⟨⟨j,by omega⟩,true⟩
  obtain ⟨pure,cw,split,short,data⟩ :=
    Y.supply (j:=jp) rfl src prev (s.endOrMem.resolve_left last)
  let E : Primary M V D n m :=
    ⟨c,tail,tape (block T f) w n,(w j).bit,⟨_,rows jp f t pure⟩,split⟩
  refine ⟨⟨jp,E,cw,rfl,rfl,fun _ => short,fun _ _ h => h,?_,?_⟩⟩
  · intro x range
    exact ⟨fun _ _ _ h run => verify_prior (j₀:=jp) T src prev range h run,
      fun _ => (data x range).1⟩
  · intro x y u h b r xb yb track check caps align lo hi
    obtain ⟨e,g⟩ := (data x xb).2 h u y b r yb track (check.2 rfl) caps align lo hi
    left
    unfold result
    rw [e,g]

end GSH.High

