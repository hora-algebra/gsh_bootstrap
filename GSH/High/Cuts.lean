import GSH.High.Arms

/-! Literal arms on integer lines. The right offsets count from the
physical cut. In a disagreement they need not match the true tile. -/
set_option autoImplicit false
namespace GSH.High
open GSH.Avoider GSH.Scan GSH.Mix.Keys GSH.Mix.Runs GSH.Mix.Period
open GSH.Mix

variable {A M V : Type} {n k i j : Nat} {τ u v x y a t r : Int} {p q : Tier}
    {s z : Step} {F : Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
variable {D : Type} {m : Nat} {T : Action A M V} {j₀ : Family n}

open GSH.Mix.Tiles

namespace Core
variable (K : Core T D n m τ k) {g g' : Grid}

def left (l : Word A) (c : Claim M V) :=
  ∃ j, (K.J.info j).2.claim=c ∧ K.leftTag j l.length l

def right (h : Line A) (g' : Grid) (c : Claim M V) (z : Nat) (S : Signal M V → Prop) :=
  ∃ j x y, (K.J.info j).2.claim=c ∧
    -K.J.N≤x ∧ x≤0 ∧ y=summand K.J.N (g' x) (K.J.info j).2.tail ∧
    K.rightTag j h y ∧
    z=((g' x).finish K.J.N+10*K.J.N).toNat ∧
    S=K.answers j h y ((g' x).finish K.J.N+20*K.J.N)

noncomputable def evaluate (f : Line A) (g : Grid) :=
  K.output f (scalar K.J.N (g 0)) ((g 0).finish K.J.N+20*K.J.N)

theorem evalProduct (f : Line A) (val : Valid K.J.N (10000000*K.J.N) g) :
    (K.evaluate f g).prefixProduct=block T f 0 ((g 0).finish K.J.N+20*K.J.N) := by
  have sz := K.J.toFrame.level (Nat.le_refl n)
  have t := scalar_bounds val
  apply K.true_product
  have room : 1000*((K.J.lev n).M+1)<K.J.N := sz.2.2.1
  omega

theorem evalFixed (val : Valid K.J.N (10000000*K.J.N) g)
    (same : Same 0 (25*K.J.N) f h) (eq : g 0=g' 0) :
    K.evaluate f g=K.evaluate h g' := by
  have t := scalar_bounds val
  have sz := (K.J.toFrame.level (Nat.le_refl n)).2.2.1
  have room : 1000*((K.J.lev n).M+1)<K.J.N := sz
  unfold evaluate
  rw [← eq]
  exact K.final_data (by omega) (fun i l u => same i l (by omega))

theorem left_at (l : Claim M V) (pos : 0≤a) :
    K.left (cut f 0 a) l ↔
      ∃ j, (K.J.info j).2.claim=l ∧ K.leftTag j a (cut f 0 a) := by
  unfold left
  rw [cut_len,Int.sub_zero,Int.toNat_of_nonneg pos]

theorem literal (val : Valid K.J.N (10000000*K.J.N) g)
    (pos : 0≤a) (same : Same 0 (30*K.J.N) (shift f a) h)
    (move : ∀ x, -K.J.N≤x → x≤0 → g (x+a)=(g' x).move a)
    {l r : Claim M V} {z : Nat} {S : Signal M V → Prop}
    (west : K.left (cut f 0 a) l) (east : K.right h g' r z S) :
    Direct T l r (K.evaluate f g) ∨
      l=r ∧ a+z=(g 0).finish K.J.N+10*K.J.N ∧ S (K.evaluate f g) := by
  obtain ⟨j,rfl,L⟩ := (K.left_at l pos).mp west
  obtain ⟨i,x,y,rfl,lo,hi,yval,R,rfl,rfl⟩ := east
  have bound : a<K.J.N := (K.J.toFrame.cut_in (K.J.left L.1.1)).2.1
  have copy := move x lo hi
  by_cases eq : j=i
  · subst i
    obtain ⟨v,rr⟩ := R.1
    obtain ⟨_,total,offset⟩ := K.J.agreed L.1 rr val copy yval
    have := scalar_bounds val
    right
    refine ⟨rfl,by omega,a,f,L,same,?_⟩
    unfold evaluate
    rw [total,show a+((g' x).finish K.J.N+20*K.J.N)=(g 0).finish K.J.N+20*K.J.N by omega]
  · have b := scalar_bounds val
    obtain ⟨e,l,u,k⟩ := scalar_error val ⟨lo,hi⟩ ⟨pos,by omega⟩ copy yval
    exact .inl (K.crossed eq L R same b.1 b.2.1 l u k)


theorem literal_supply (val : Valid K.J.N (10000000*K.J.N) g)
    (f : Line A) (c : Claim M V) :
    ∃ a : Int, 0≤a ∧ a≤K.J.N ∧
      ∀ h g', Same 0 (30*K.J.N) (shift f a) h → g 0=(g' (-a)).move a →
      ∃ z S, K.left (cut f 0 a) c ∧ K.right h g' c z S ∧
        a+z=(g 0).finish K.J.N+10*K.J.N ∧ S (K.evaluate f g) ∧
        ∀ s, S s → s=K.evaluate f g ∨ Direct T c c s := by
  have size := scalar_bounds val
  obtain ⟨j,x,y,v,name,choice,L,R,total,check,more⟩ :=
    K.offer f size.1 size.2.1 c (mode K.J.N (g 0))
  have lo : 0≤x := (K.J.toFrame.cut_in (K.J.left L)).1
  have hi : x<K.J.N := (K.J.toFrame.cut_in (K.J.left L)).2.1
  refine ⟨x,lo,Int.le_of_lt hi,?_⟩
  intro h g' same move
  obtain ⟨exactY,west,east⟩ := K.J.supply L R val total choice move
  obtain ⟨rows,ok⟩ := more h same
  have tag : K.leftTag j x (cut f 0 x) := ⟨west,check⟩
  have offset : (g 0).finish K.J.N=(g' (-x)).finish K.J.N+x := by
    rw [move]
    simp [Tile.finish,Tile.move]
    omega
  let r := (g' (-x)).finish K.J.N+20*K.J.N
  have eq : x+r=(g 0).finish K.J.N+20*K.J.N := by unfold r;omega
  have enough := ok r (by omega) (by omega)
  rw [eq] at enough
  have arm : K.right h g' c ((g' (-x)).finish K.J.N+10*K.J.N).toNat
      (K.answers j h y r) :=
    ⟨j,-x,y,name,by omega,by omega,exactY,⟨⟨v,east⟩,rows⟩,rfl,rfl⟩
  refine ⟨_,_,(K.left_at c lo).mpr ⟨j,name,tag⟩,arm,by omega,?_,enough⟩
  exact ⟨x,f,tag,same,by rw [total,eq];rfl⟩

end Core
end GSH.High
