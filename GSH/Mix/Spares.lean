module

public import GSH.Mix.Budgets

@[expose] public section

/-!
Choosing many spare positions. A request can have its own tag pool,
veto set and attempted position of each tag. A new forbidden interval
of radius 2k₀ costs at most 4k₀+1 eligible tags in any pool. The loss
estimate remains valid when certain individual tags have already been
discarded. No simultaneous fixed lift or phase for different requests
is needed.
-/

set_option autoImplicit false
namespace GSH.Mix.Budgets
open GSH.Mix.Mixed GSH.Mix.Carry

variable {Q T : Type} {k k₀ b kQ s₀ Kf B : Nat}

/-- The bound on a single previous placement uses injectivity only
among the surviving attempts in this request. -/
def safe (k₀ : Nat) (x y : Int) :=
  x+2*(k₀:Int)<y ∨ y+2*(k₀:Int)<x

structure Supply (Q T : Type) where
  pool : Q → List T
  lost : Q → T → Prop
  gap : Q → T → Int
  nodup : ∀ q, (pool q).Nodup
  once : ∀ q t u, t∈pool q → u∈pool q → ¬lost q t → ¬lost q u →
    gap q t=gap q u → t=u

namespace Supply
variable (s : Supply Q T)

def usable (q : Q) (u : T) := u∈s.pool q ∧ ¬s.lost q u

def blocks (k₀ : Nat) (q : Q) (x : Int) (u : T) :=
  s.usable q u ∧ ¬safe k₀ (s.gap q u) x

theorem cost_of_gap (k₀ : Nat) (q : Q) (x : Int) :
    Small (s.blocks k₀ q x) (4*k₀+1) := by
  apply (Rows.int_range (x-2*(k₀:Int)) (4*k₀+1)).inverse (s.gap q)
  · rintro t ⟨_,bad⟩
    unfold safe at bad
    omega
  · rintro t u ⟨⟨tt,tl⟩,_⟩ ⟨⟨ut,ul⟩,_⟩ eq
    exact s.once q t u tt ut tl ul eq

def point (z : Q × T) := s.gap z.1 z.2

theorem next (k₀ : Nat) (q : Q) (l : List (Q × T))
    (cost : Small (s.lost q) B)
    (room : B+l.length*(4*k₀+1)<(s.pool q).length) :
    ∃ t, s.usable q t ∧ ∀ z, z∈l → safe k₀ (s.gap q t) (s.point z) := by
  have few := Small.overList (r:=fun z => s.blocks k₀ q (s.point z)) l
    (fun z _ => s.cost_of_gap k₀ q (s.point z))
  obtain ⟨t,ok,free⟩ := (cost.or few).avoid (s.nodup q) room
  have clean : s.usable q t := ⟨ok,fun bad => free (.inl bad)⟩
  exact ⟨t,clean,fun z hz => Classical.byContradiction
    (fun bad => free (.inr ⟨z,hz,clean,bad⟩))⟩

theorem choose (k₀ : Nat) (requests : List Q)
    (cost : ∀ q, q∈requests → Small (s.lost q) B)
    (room : ∀ q, q∈requests → B+requests.length*(4*k₀+1)<(s.pool q).length) :
    ∃ result : List (Q × T), result.map Prod.fst=requests ∧
      (∀ z, z∈result → s.usable z.1 z.2) ∧
      result.Pairwise (fun z z' => safe k₀ (s.point z) (s.point z')) := by
  induction requests with
  | nil => exact ⟨[],by simp⟩
  | cons q requests ih =>
    have lt : requests.length*(4*k₀+1)≤(q::requests).length*(4*k₀+1) :=
      Nat.mul_le_mul_right _ (by simp)
    obtain ⟨l,ordered,usable,pairs⟩ :=
      ih (fun t h => cost _ (by simp [h]))
        (fun t h => by have := room t (by simp [h]);omega)
    have ll : l.length=requests.length := by rw [←ordered,List.length_map]
    obtain ⟨t,good,away⟩ :=
      s.next k₀ q l (cost q (by simp)) (by
        rw [ll]
        have := room q (by simp)
        omega)
    refine ⟨(q,t)::l,by simp [ordered],?_,List.pairwise_cons.mpr ⟨away,pairs⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with eq|mem
    · exact eq.symm ▸ good
    · exact usable _ mem

theorem angular (requests : List Q) (size : requests.length≤s₀)
    (cost : ∀ q, q∈requests → Small (s.lost q) (independent k₀ b kQ s₀ Kf))
    (room : ∀ q, q∈requests → supply k k₀ b kQ s₀ Kf≤(s.pool q).length) :
    ∃ result : List (Q × T), result.map Prod.fst=requests ∧
      (∀ z, z∈result → s.usable z.1 z.2) ∧
      result.Pairwise (fun z z' => safe k₀ (s.point z) (s.point z')) := by
  apply s.choose k₀ requests cost
  intro q h
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _)
    (Nat.lt_of_lt_of_le (copy_cost k k₀ b kQ s₀ Kf) (room q h))

end Supply

/-- Source of the injectivity used for a positive pool. If a fixed gap
is attained twice the same lift e is used, and e fixes its full index.
This accommodates different realizations with variable nominal lengths. -/
theorem positive_once {p c e f a b : Int} {x y : T}
    {line : Line} {book : Addresses.Book T}
    (short : line.P<line.S)
    (active : 0≤a ∧ a<line.P ∧ c=p+a+e*line.S)
    (active' : 0≤b ∧ b<line.P ∧ c=p+b+f*line.S)
    (tag : Close book.order e (book.addr x) 0)
    (tag' : Close book.order f (book.addr y) 0) : x=y := by
  have pos := line.positive
  have one : ∀ g h : Int, c-p-line.P<g*line.S → h*line.S≤c-p → h≤g := by
    intro g h lo hi
    by_cases ok : h≤g
    · exact ok
    · have gt := Int.mul_le_mul_of_nonneg_right (show g+1≤h by omega)
        (show 0≤line.S by omega)
      rw [Int.add_mul,Int.one_mul] at gt
      omega
  have eq := Int.le_antisymm (one f e (by omega) (by omega)) (one e f (by omega) (by omega))
  rw [eq] at tag
  exact Option.some.inj (book.injective (i:=some y) (tag.symm.trans tag'))

theorem ordinary_once {p c a b α β : Int} {x y : T}
    {D N R : Int} {register : Line.Register T N R} (pos : 0≤R)
    (left : Angular.Ordinary D α) (left' : Angular.Ordinary D β)
    (active : c=p+a*D+α) (active' : c=p+b*D+β)
    (tag : register.used x a) (tag' : register.used y b) : x=y := by
  obtain ⟨eq,_⟩ := Angular.left_unique left left' active active'
  exact register.sep _ _ _ _ tag tag' (eq ▸ (Close.refl _ _).mono pos)

end GSH.Mix.Budgets
