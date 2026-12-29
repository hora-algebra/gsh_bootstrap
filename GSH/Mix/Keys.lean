module

public import GSH.Mix.PureGrid
public import GSH.Mix.Patterns

@[expose] public section

/-!
Alternative literal-key markers with strict neighboring minima and
priority for the first failing letter of a short-period prefix.
No elementary bound on the domination distance is needed here.
-/

set_option autoImplicit false
namespace GSH.Mix.Keys
open GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Microscopic GSH.Mix.Patterns

variable {A : Type} {g x y z : Int} {f h : Int → A} {n : Nat}

theorem numbering (l : List A) :
    ∃ r : A → Nat, (∀ a, a ∈ l → r a<l.length) ∧
      (∀ a b, a ∈ l → b ∈ l → r a=r b → a=b) := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨f,short,inj⟩ := ih
    let r := fun b => if b=a then l.length else f b
    have only : ∀ b, b ∈ a::l → b≠a → b ∈ l := by
      intro b h ne
      exact (List.mem_cons.mp h).resolve_left ne
    refine ⟨r,?_,?_⟩
    · intro b h
      unfold r
      split
      · simp
      · rename_i diff
        have := short _ (only _ h diff)
        simp
        omega
    · intro b c hb hc eq
      unfold r at eq
      split at eq <;> split at eq
      · exact Eq.trans ‹b=a› ‹c=a›.symm
      · rename_i h
        have := short _ (only _ hc h)
        omega
      · have := short _ (only _ hb ‹b≠a›)
        omega
      · exact inj _ _ (only _ hb ‹b≠a›) (only _ hc ‹c≠a›) eq

structure Ranks (A : Type) (g : Int) (n : Nat) where
  rank : List A → Nat
  bound : ∀ a, a.length=(20*g).toNat → rank a<n
  inject : ∀ a b, a.length=(20*g).toNat → b.length=(20*g).toNat →
    rank a=rank b → a=b

theorem ranks (a : Small (fun _ : A => True) n) (g : Int) :
    Nonempty (Ranks A g (n^(20*g).toNat)) := by
  obtain ⟨l,le,all⟩ := exact_lists a (20*g).toNat
  obtain ⟨r,bound,ok⟩ := numbering l
  have cover : ∀ x : List A, x.length=(20*g).toNat → x ∈ l :=
    fun x h => all x ⟨h,fun _ _ => trivial⟩
  exact ⟨⟨r,fun x h => Nat.lt_of_lt_of_le (bound _ (cover _ h)) le,
    fun x y a b => ok _ _ (cover _ a) (cover _ b)⟩⟩

def spelling (f : Int → A) (g x : Int) :=
  (List.range (20*g).toNat).map (fun i : Nat => f (x+i))

theorem length (f : Int → A) (g x : Int) :
    (spelling f g x).length=(20*g).toNat := by simp [spelling]

def eligible (f : Int → A) (g x : Int) := ¬Low (g-1) x (x+20*g) f
def priority (f : Int → A) (g x : Int) := Low (g-1) x (x+20*g-1) f

def Adj (g x y : Int) := x≠y ∧ x<y+g ∧ y<x+g

theorem Adj.flip (h : Adj g x y) : Adj g y x :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem key_difference (a : eligible f g x)
    (lt : x<y) (near : y<x+g) : spelling f g x≠spelling f g y := by
  intro same
  apply a
  have real : Local x (x+20*g) (y-x) f := by
    intro i lo hi
    have k := (List.map_inj_left.mp same) (i-x).toNat (List.mem_range.mpr (by omega))
    rw [show i+(y-x)=y+((i-x).toNat:Int) by omega]
    rw [show x+((i-x).toNat:Int)=i by omega] at k
    exact k.symm
  obtain ⟨word,per,matchF⟩ := extend (by omega) real
  exact ⟨y-x,word,by omega,by omega,per,matchF⟩

theorem priority_difference (a : eligible f g x) (first : priority f g x)
    (lt : x<y) (near : y<x+g) : ¬priority f g y := by
  rintro ⟨p,h,pp,hp,per,e⟩
  obtain ⟨q,k,pq,hq,rep,t⟩ := first
  have same : k=h := fine_wilf (l:=y) (r:=x+20*g-1) pq pp rep per (by omega)
    (fun i l r => (t _ (by omega) r).symm.trans (e _ l (by omega)))
  subst h
  apply a
  refine ⟨q,k,pq,hq,rep,?_⟩
  intro i l r
  by_cases prev : i<x+20*g-1
  · exact t i l prev
  · exact e i (by omega) (by omega)


namespace Ranks
variable (r : Ranks A g n)

open Classical in
noncomputable def value (f : Int → A) (x : Int) : Nat :=
  if priority f g x then 0 else r.rank (spelling f g x)+1

def chosen (f : Int → A) (x : Int) : Prop :=
  eligible f g x ∧ ∀ y, eligible f g y → Adj g x y → r.value f x<r.value f y

theorem bound_value (f : Int → A) (x : Int) : r.value f x≤n := by
  have := r.bound _ (length f g x)
  unfold value
  split <;> omega

theorem no_tie {x y : Int} (a : eligible f g x) (b : eligible f g y) (near : Adj g x y) :
    r.value f x ≠ r.value f y := by
  have ordered : ∀ t u, eligible f g t → t<u → u<t+g →
      r.value f t ≠ r.value f u := by
    intro t u good lt short eq
    unfold value at eq
    split at eq <;> split at eq
    · exact priority_difference good ‹priority f g t› lt short ‹priority f g u›
    · omega
    · omega
    · exact key_difference good lt short (r.inject _ _ (length f g t) (length f g u)
        (by omega))
  unfold Adj at near
  by_cases dir : x<y
  · exact ordered x y a dir near.2.2
  · exact (ordered y x b (by omega) near.2.1).symm

theorem selected (a : eligible f g x) (special : priority f g x) : r.chosen f x := by
  refine ⟨a,?_⟩
  intro y hy near
  have neq := r.no_tie a hy near
  have h : r.value f x=0 := by rw [value,ite_eq_left special]
  omega

theorem spaced : Spaced (r.chosen f) g := by
  intro x y a b lt
  by_cases short : y<x+g
  · have near : Adj g x y := by unfold Adj;omega
    have := a.2 _ b.1 near
    have := b.2 _ a.1 near.flip
    omega
  omega

theorem descends (p : 0<g) (a : eligible f g x) :
    ∃ y, r.chosen f y ∧ x≤y+(r.value f x)*g ∧ y≤x+(r.value f x)*g := by
  let k := r.value f x
  have e : r.value f x=k := rfl
  clear_value k
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases next : ∃ y, eligible f g y ∧ Adj g x y ∧ r.value f y<r.value f x
    · obtain ⟨y,c,near,lt⟩ := next
      obtain ⟨z,chosen,lo,hi⟩ := ih (r.value f y) (by omega) c rfl
      have gain := Int.mul_le_mul_of_nonneg_right
        (show (r.value f y:Int)+1≤r.value f x by omega) (Int.le_of_lt p)
      rw [Int.add_mul,Int.one_mul] at gain
      unfold Adj at near
      exact ⟨z,chosen,by omega,by omega⟩
    have nonneg := Int.mul_nonneg (show (0:Int)≤r.value f x by omega) (Int.le_of_lt p)
    refine ⟨x,⟨a,?_⟩,by omega,by omega⟩
    intro y hy near
    have diff := r.no_tie a hy near
    have notlt : ¬r.value f y<r.value f x := fun h => next ⟨y,hy,near,h⟩
    omega

theorem domination (p : 0<g) (a : eligible f g x) :
    ∃ y, r.chosen f y ∧ x≤y+n*g ∧ y≤x+n*g := by
  obtain ⟨y,c,lo,hi⟩ := r.descends p a
  have h := r.bound_value f x
  have := Int.mul_le_mul_of_nonneg_right (show (r.value f x:Int)≤n by omega) (Int.le_of_lt p)
  exact ⟨y,c,by omega,by omega⟩


end Ranks

def MatchAt (f h : Int → A) (x y width : Int) :=
  ∀ i, 0≤i → i<width → f (x+i)=h (y+i)

theorem MatchAt.flip {width : Int} (a : MatchAt f h x y width) :
    MatchAt h f y x width := fun i lo hi => (a i lo hi).symm

theorem MatchAt.low {width Q : Int} (a : MatchAt f h x y width)
    (b : Low Q x (x+width) f) : Low Q y (y+width) h := by
  obtain ⟨q,u,pq,bq,per,s⟩ := b
  refine ⟨q,fun i => u (x-y+i),pq,bq,per.translate _,?_⟩
  intro i lo hi
  have e := a (i-y) (by omega) (by omega)
  rw [show y+(i-y)=i by omega] at e
  dsimp
  rw [←e,show x-y+i=x+(i-y) by omega]
  exact s _ (by omega) (by omega)

theorem MatchAt.elig (a : MatchAt f h x y (20*g)) :
    eligible f g x ↔ eligible h g y :=
  ⟨fun e bad => e (a.flip.low bad),fun e bad => e (a.low bad)⟩

theorem MatchAt.prio (a : MatchAt f h x y (20*g)) :
    priority f g x ↔ priority h g y := by
  have b : MatchAt f h x y (20*g-1) := fun i lo hi => a i lo (by omega)
  unfold priority
  rw [show x+20*g-1=x+(20*g-1) by omega,show y+20*g-1=y+(20*g-1) by omega]
  exact ⟨b.low,b.flip.low⟩

namespace Ranks
variable (r : Ranks A g n)

theorem value_eq (a : MatchAt f h x y (20*g)) :
    r.value f x=r.value h y := by
  have word : spelling f g x=spelling h g y := by
    apply List.map_inj_left.mpr
    intro i hi
    have := List.mem_range.mp hi
    exact a _ (by omega) (by omega)
  unfold value
  rw [word]
  by_cases h₀ : priority f g x
  · rw [ite_eq_left h₀,ite_eq_left (a.prio.mp h₀)]
  · rw [ite_eq_right h₀,ite_eq_right (fun h => h₀ (a.prio.mpr h))]

theorem transport (p : 0<g) (a : MatchAt f h (x-g) (y-g) (22*g))
    (selected : r.chosen f x) : r.chosen h y := by
  have around : ∀ j, -g≤j → j≤g → MatchAt f h (x+j) (y+j) (20*g) := by
    intro j left right i lo hi
    have t := a (g+j+i) (by omega) (by omega)
    rw [show x-g+(g+j+i)=x+j+i by omega,show y-g+(g+j+i)=y+j+i by omega] at t
    exact t
  have center : MatchAt f h x y (20*g) := by simpa using around 0 (by omega) (by omega)
  refine ⟨center.elig.mp selected.1,?_⟩
  intro u e adj
  unfold Adj at adj
  have b := around (u-y) (by omega) (by omega)
  rw [show y+(u-y)=u by omega] at b
  rw [←r.value_eq center,←r.value_eq b]
  exact selected.2 _ (b.elig.mpr e) (by unfold Adj;omega)

def future (f : Int → A) (x : Int) := r.chosen f (x+40*g)
def past (f : Int → A) (x : Int) := r.chosen f (x-60*g)

theorem fwd (p : 0<g) : Terminal.FutureRule r.future (61*g) := by
  intro f h x eq hit
  apply r.transport p _ hit
  intro i lo hi
  exact (eq _ (by omega) (by omega)).symm

theorem bwd (p : 0<g) : Prefixes.PastRule r.past (61*g) := by
  intro f h x eq hit
  apply r.transport p _ hit
  intro i lo hi
  exact (eq _ (by omega) (by omega)).symm

theorem fwd_space (f : Int → A) : Spaced (r.future f) g := by
  intro x y a b lt
  have := r.spaced (f:=f) _ _ a b (by omega)
  omega

theorem bwd_space (f : Int → A) : Spaced (r.past f) g := by
  intro x y a b lt
  have := r.spaced (f:=f) _ _ a b (by omega)
  omega

theorem key {signals : List Int}
    (all : ∀ z, z ∈ signals → r.future f z) : Tiles.Keys f signals g := by
  intro z mark q pos small regular
  obtain ⟨u,per,agree⟩ := extend pos regular
  apply (all _ mark).1
  rw [show z+40*g+20*g=z+60*g by omega]
  exact ⟨q,u,pos,by omega,per,agree⟩

end Ranks
end GSH.Mix.Keys
