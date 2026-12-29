module

public import GSH.Mix.Caps
public import GSH.Mix.Products

@[expose] public section

/-!
Instantiation of the two-branch replay bound on the underlying word.
The geometry inputs are per-reading inequalities, the periodic band
and the physical cap formula. No bound on possible future words, cut
displacements or numbers of levels enters the resulting cost.
-/

set_option autoImplicit false
namespace GSH.Mix.Rows
open GSH.Mix.Period GSH.Mix.Runs GSH.Mix.Moving GSH.Mix.Products

variable {A M X Y : Type}

structure Family (X A M : Type) where
  k : Nat
  j : Nat
  n : Nat
  f : Int → A
  η : Products.Map f M
  e : Caps.Data X
  path : X → Path
  entry : X → Nat → M × Bool
  ρ : Nat → Int
  C : Nat → Int
  d : Nat → Int
  names : Nat → Nat
  key : ∀ i, Keys.Ranks A (d i) (names i)
  positive : ∀ i, 0<ρ i
  separated : ∀ i, 3*ρ i≤d i

namespace Family

variable (a : Family X A M)

def off (x : X) (i : Nat) := a.e.frame a.j x i

def view (x : X) : Path where
  ref := fun i => (a.path x).ref i-a.off x i
  atLevel := fun i => localize ((a.path x).atLevel i) (a.off x i)

noncomputable def suffix (u : Y → X) : Suffix Y (M × Bool) where
  marks := fun y i t => (a.key i).future a.f (a.off (u y) i + t)
  cap := fun y i => a.e.location a.j (u y) i
  rad := a.ρ
  path := fun y => a.view (u y)
  entry := fun y => a.entry (u y)

def ReadsAt (x : X) (i : Nat) :=
  Reads ((a.key i).future a.f) (a.e.cap x i) (a.e.cap x i) (a.ρ i)
     ((a.path x).ref i) ((a.path x).atLevel i)

/-- The input ranges for one fixed band, trial error and remainders.
For an A target set j=0. For a P target j is its own level index.
For a P source set k=h+1 so the overwritten entry at h+1 is free. -/
structure Valid (l r q : Int) (h : Int → A) : Prop where
  reads : ∀ x i, a.k≤i → i≤a.n → a.ReadsAt x i
  jump : ∀ x i, a.k≤i → i<a.n →
    (a.path x).ref (i+1)=((a.path x).atLevel i).answer+a.C (i+1)
  increasing : ∀ x i, a.k≤i → i<a.n →
    ((a.path x).atLevel i).rep≤((a.path x).atLevel (i+1)).rep
  letters : ∀ x i, a.k≤i → i<a.n →
    a.entry x (i+1)=Tail a.η.val (a.path x) i
  envelope : ∀ i, a.k≤i → i≤a.n → i≠a.j → ∃ L H W : Int,
    H-L+W<a.ρ i ∧ (∀ x, L≤(a.path x).ref i-a.e.cut x ∧
        (a.path x).ref i-a.e.cut x≤H) ∧
    (∀ x y, a.e.cut x-a.off x i-(a.e.cut y-a.off y i)≤W)
  literal : a.k<a.j → Periodic q h ∧ Same l r a.f h
  phase : ∀ x y, a.k<a.j → a.e.cut x%q=a.e.cut y%q
  below : ∀ x i, a.k≤i → i≤a.n → i<a.j →
    l≤(a.path x).ref i-a.ρ i ∧ a.e.cap x i+61*a.d i≤r
  /- This extra width condition keeps the right side of the shifted
  query observable even when a legal cap varies with the sector. -/
  margin : ∀ x y i, a.k≤i → i≤a.n → i<a.j →
    l≤a.e.cut x+((a.path y).ref i-a.e.cut y)-a.ρ i
  pure : a.k≤a.j → a.j≤a.n → Low (a.d a.j-1) l r a.f
  crossover : ∀ x, a.k≤a.j → a.j≤a.n →
    l≤(a.path x).ref a.j-a.ρ a.j ∧ (a.path x).ref a.j+60*a.d a.j≤r ∧
      r-60*a.d a.j≤a.e.cap x a.j

theorem dpos (i : Nat) : 0<a.d i := by
  have := a.positive i
  have := a.separated i
  omega

theorem none_shift (x : X) {i : Nat} (late : a.j≤i) : a.off x i=0 :=
  ite_eq_right (by omega)

theorem shift (x : X) {i : Nat} (early : i<a.j) : a.off x i=a.e.cut x :=
  ite_eq_left early

theorem steady (x : X) {i : Nat} (ordinary : i+1≠a.j) :
    a.off x (i+1)=a.off x i := by
  unfold off Caps.Data.frame
  split <;> split <;> omega

variable {a} {l r q : Int} {h : Int → A} {i : Nat} {x y : X}

theorem close (b : Valid a l r q h) (lo : a.k≤i) (hi : i≤a.n) (ordinary : i≠a.j) :
    Near (a.ρ i) ((a.view x).ref i) ((a.view y).ref i) := by
  obtain ⟨L,H,W,w,range,variation⟩ := b.envelope i lo hi ordinary
  have := range x
  have := range y
  have := variation x y
  have := variation y x
  unfold Near view
  dsimp
  omega

theorem same_tape (b : Valid a l r q h) (lo : a.k≤i) (hi : i≤a.n)
    (common : a.e.location a.j x i=a.e.location a.j y i)
    (z : Int) (zl : (a.view y).ref i-a.ρ i≤z) (zu : z<a.e.location a.j x i) :
    (a.key i).future a.f (a.off y i+z) ↔
      (a.key i).future a.f (a.off x i+z) := by
  by_cases early : i<a.j
  · obtain ⟨per,pure⟩ := b.literal (by omega)
    have left := b.below x i lo hi early
    have right := b.below y i lo hi early
    have change := b.margin x y i lo hi early
    unfold view at zl
    dsimp at zl
    unfold Caps.Data.location at common zu
    change a.e.cap x i-a.off x i=a.e.cap y i-a.off y i at common
    change z<a.e.cap x i-a.off x i at zu
    rw [a.shift x early,a.shift y early] at common
    rw [a.shift x early] at zu
    rw [a.shift y early] at zl
    rw [a.shift x early,a.shift y early]
    exact (a.key i).common (a.dpos i) per pure (b.phase y x (by omega))
      (by omega) (by omega)
  rw [a.none_shift x (by omega),a.none_shift y (by omega)]

theorem across (b : Valid a l r q h) (lo : a.k≤a.j) (hi : a.j≤a.n)
    (same : a.e.location a.j x a.j = a.e.location a.j y a.j) :
    (a.view x).atLevel a.j=(a.view y).atLevel a.j := by
  have c : a.e.cap x a.j=a.e.cap y a.j := by
    simpa [Caps.Data.location,Caps.Data.frame] using same
  have state : ∀ z, First ((a.key a.j).future a.f) (a.e.cap z a.j)
      (r-60*a.d a.j) ((a.path z).atLevel a.j).answer ∧
      ((a.path z).atLevel a.j).back=false ∧
      ((a.path z).atLevel a.j).rep=((a.path z).atLevel a.j).answer := by
    intro z
    obtain ⟨l₁,l₂,l₃⟩ := b.crossover z lo hi
    exact (a.key a.j).cross (a.dpos _) (b.pure lo hi) l₁ l₂
      (a.positive _) l₃ (b.reads z _ lo hi)
  obtain ⟨px,bx,rx⟩ := state x
  obtain ⟨py,by',ry⟩ := state y
  rw [c] at px
  have ans := px.unique py
  simp only [view,off,Caps.Data.frame,ite_eq_right (Nat.lt_irrefl a.j),localize,
    bx,by',rx,ry,ans]

theorem rep_bounds (b : Valid a l r q h)
    (lo : a.k≤i) (hi : i≤a.n) (early : i<a.j) :
    l≤((a.path x).atLevel i).rep ∧ ((a.path x).atLevel i).rep≤r := by
  have d := a.dpos i
  have left := b.below x _ lo hi early
  have pos := a.positive i
  have z := b.reads x i lo hi
  unfold ReadsAt at z
  have := z.first.lo
  have := z.first.hi
  cases e : ((a.path x).atLevel i).back with
  | false =>
    have := z.repEq e
    split at this <;> omega
  | true =>
    have := z.backHit e
    omega

theorem product (b : Valid a l r q h) (lo : a.k≤i) (hi : i<a.n) (ordinary : i+1≠a.j)
    (prev : (a.view x).atLevel i=(a.view y).atLevel i)
    (cur : (a.view x).atLevel (i+1)=(a.view y).atLevel (i+1)) :
    a.entry x (i+1)=a.entry y (i+1) := by
  have pb := congrArg Reading.back prev
  have cb := congrArg Reading.back cur
  have pr := congrArg Reading.rep prev
  have cr := congrArg Reading.rep cur
  simp only [view,localize,a.steady x ordinary,a.steady y ordinary] at pb cb pr cr
  rw [b.letters _ _ lo hi,b.letters _ _ lo hi,Tail,Tail,pb,cb]
  congr 1
  by_cases early : i+1<a.j
  · obtain ⟨per,pure⟩ := b.literal (by omega)
    have ax := rep_bounds (x:=x) b lo (by omega) (by omega : i<a.j)
    have ay := rep_bounds (x:=y) b lo (by omega) (by omega : i<a.j)
    have bx := rep_bounds (x:=x) (i:=i+1) b (by omega) hi early
    have by' := rep_bounds (x:=y) (i:=i+1) b (by omega) hi early
    have order := b.increasing x i lo hi
    rw [a.shift x (by omega),a.shift y (by omega)] at pr cr
    let w := ((a.path x).atLevel (i+1)).rep-((a.path x).atLevel i).rep
    have phi := Residues.congr_add (b.phase x y (by omega)) (congrArg (fun t => t%q) pr)
    rw [show a.e.cut x+(((a.path x).atLevel i).rep-a.e.cut x)=((a.path x).atLevel i).rep by omega,
      show a.e.cut y+(((a.path y).atLevel i).rep-a.e.cut y)=((a.path y).atLevel i).rep by omega] at phi
    have eq := Products.same_product a.η per pure (s:=w) phi ⟨ax.1,ay.1⟩
      (by unfold w;omega) (by unfold w;omega)
    rw [show ((a.path x).atLevel i).rep+w=((a.path x).atLevel (i+1)).rep by unfold w;omega,
      show ((a.path y).atLevel i).rep+w=((a.path y).atLevel (i+1)).rep by unfold w;omega] at eq
    exact eq
  rw [a.none_shift x (by omega),a.none_shift y (by omega),Int.sub_zero,Int.sub_zero] at pr cr
  rw [pr,cr]



theorem sector (b : Valid a l r q h) (u : Y → X)
    (caps : ∀ y z i, a.k≤i → i≤a.n →
      a.e.location a.j (u y) i=a.e.location a.j (u z) i) :
    Sector (a.suffix u) a.k a.j a.n := by
  refine ⟨?_,caps,?_,?_,?_,?_⟩
  · intro y i lo hi
    have a₁ := b.reads (u y) i lo hi
    unfold ReadsAt at a₁
    exact a₁.localize (a.off (u y) i)
  · intro y z i lo hi ordinary
    refine ⟨a.positive i,close b lo hi ordinary,?_,
      same_tape b lo hi (caps y z i lo hi)⟩
    intro t v mt mv lower upper
    simp only [suffix] at lower upper
    have gap := (a.key i).spacing a.f (a.separated i)
      (a.off (u y) i+t) (a.off (u y) i+v) mt mv (by omega) (by omega)
    omega
  · intro lo hi y z
    exact across b lo hi (caps y z a.j lo hi)
  · intro y z i lo hi ordinary eq
    have ans := congrArg Reading.answer eq
    simp only [suffix,view,localize] at ans ⊢
    rw [b.jump _ _ lo hi,b.jump _ _ lo hi,a.steady _ ordinary,a.steady _ ordinary]
    omega
  · intro y z i lo hi ordinary prev cur
    exact product b lo hi ordinary prev cur

def row (a : Family X A M) (blank : M × Bool) (x : X) (i : Nat) :=
  if a.k≤i ∧ i≤a.n then a.entry x i else blank

theorem count {m : Nat} (b : Valid a l r q h)
    (size : Small (fun _ : M × Bool => True) m) (blank : M × Bool)
    (parts : ∃ color : X → Bool × Bool, ∀ x y, color x=color y →
       ∀ i, a.k≤i → i≤a.n → a.e.location a.j x i=a.e.location a.j y i) :
    Small (fun f => ∃ x, a.row blank x=f) (4*(2*(m*m))) := by
  obtain ⟨color,pc⟩ := parts
  have each : ∀ c : Bool × Bool, True →
      Small (fun f => ∃ x, color x=c ∧ a.row blank x=f) (2*(m*m)) := by
    intro c _
    let Z := {x : X // color x=c}
    have sec := sector b (fun z : Z => z.val)
      (fun y z => pc _ _ (y.property.trans z.property.symm))
    apply (sec.list blank size).implies
    rintro f ⟨x,hx,eq⟩
    exact ⟨⟨x,hx⟩,eq⟩
  have all := (twoBits.allpairs twoBits).bind
    (r:=fun c f => ∃ x, color x=c ∧ a.row blank x=f) each
  exact all.implies fun f ⟨x,e⟩ => ⟨color x,trivial,x,rfl,e⟩

end Family

abbrev Params := Int × Int × Int × Int

def inRange (r D : Nat) (v : Params) :=
  (-(r:Int)≤v.1 ∧ v.1≤r) ∧ (0≤v.2.1 ∧ v.2.1<D) ∧
    (0≤v.2.2.1 ∧ v.2.2.1<D) ∧ (0≤v.2.2.2 ∧ v.2.2.2<D)

theorem int_range (L : Int) (b : Nat) :
    Small (fun z : Int => L≤z ∧ z<L+b) b := by
  refine ⟨(List.range b).map (fun i : Nat => L+i),by simp,?_⟩
  intro z hz
  exact List.mem_map.mpr ⟨(z-L).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem params (r D : Nat) :
    Small (inRange r D) ((2*r+1)*(D*(D*D))) := by
  have a := int_range (-(r:Int)) (2*r+1)
  have b := int_range 0 D
  apply (a.both (b.both (b.both b))).implies
  intro x hx
  unfold inRange at hx
  dsimp
  omega

theorem all_rows {r D m : Nat} {rows : Params → X → Prop}
    (per : ∀ v, inRange r D v → Small (rows v) (4*(2*(m*m))))
    (positive : 0<m) :
    Small (fun z => ∃ v, inRange r D v ∧ rows v z) (100000*(2*r+1)*(D+1)^4*m^6) := by
  apply ((params r D).bind per).mono
  have d : D*(D*D)≤(D+1)^4 := by
    have t := Nat.mul_le_mul (Nat.le_succ D)
      (Nat.mul_le_mul (Nat.le_succ D) (Nat.le_succ D))
    exact Nat.le_trans t (by rw [show (D+1)*(D+1)= (D+1)^2 by grind,
      Nat.mul_comm (D+1),←Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have m' : m*m≤m^6 := by
    rw [show m*m=m^2 by grind]
    exact Nat.pow_le_pow_right positive (by omega)
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left (2*r+1) d)
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 m'))
  apply Nat.le_trans h
  have le := Nat.mul_le_mul_right ((2*r+1)*(D+1)^4*m^6) (by decide : 4*2≤100000)
  grind

end GSH.Mix.Rows
