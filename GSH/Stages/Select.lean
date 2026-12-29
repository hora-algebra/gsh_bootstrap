module

public import GSH.Stages.Reader

@[expose] public section

/-!
Selecting a label after the desired total is known, then a preliminary
tag with that label, with arbitrary local data and prescribed zero bits.
The first lemma strengthens the cover statement for GSH.Signals.Layout
to any label outside its explicit obstructions.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack Signals
variable {s k : Nat} {δ : Int} {A C D : Type} {d : Domain s δ}
    {E : Fin s → Type} {i : Fin s}

theorem prescribed (G : Layout C D δ k) (z : G.X)
    (h : ∀ j, Digit (G.base.B j) (z j)) (js : List G.I) (len : js.length ≤ k)
    (a : C) (np : ¬ popular (G.pattern z) a) (om : omits (G.read z) a)
    (av : a ∉ js.filterMap G.avoidLab) (v : D) :
    ∃ u x y, G.lab u=a ∧ G.aux u=v ∧ G.L u x ∧ G.R u y ∧ valSum x y=z ∧
      ∀ j ∈ js, ∀ x', G.L u x' → x' j=x j := by
  obtain ⟨b,lo,hi,cl,cr⟩ := G.cyc.full a (z G.first)
  let bb : Fin G.cyc.m.toNat := ⟨b.toNat,by omega⟩
  obtain ⟨u,p,c⟩ := propose (popular (G.pattern z)) (G.H z)
  obtain ⟨t,f,pr,tab,zeros⟩ :=
    G.A.cover (a,v,bb,G.read z) u (G.pattern z) (js.filterMap G.bitRequest)
      (Nat.le_trans (List.length_filterMap_le ..) len)
  have lab : G.lab t=a := by rw [Layout.lab,f]
  have data : G.aux t=v := by rw [Layout.aux,f]
  have claim : G.claim t=G.read z := by rw [Layout.claim,f]
  have anchor : G.anchor t=b := by simp only [Layout.anchor,f,bb,Int.toNat_of_nonneg lo]
  obtain ⟨x,y,l,r,eq⟩ := Layout.split t z h
  have yy : y G.first=z G.first-b := by
    have e := congrFun eq G.first
    simp only [valSum,Layout.anchor_known l,anchor] at e
    omega
  have ok := Layout.both l r (by rw [lab,anchor]; exact cl) (by rw [lab,yy]; exact cr)
    (by rw [lab,eq]; exact np) (by rw [claim,lab]; exact om)
    (by rw [eq]; exact tab) (by rw [eq,pr]; exact p)
    (by rw [eq,pr]; exact c) (by rw [eq,claim])
  exact ⟨t,x,y,lab,data,ok.1,ok.2,eq,Layout.fixed l (by rw [lab]; exact av) zeros⟩

theorem common_cost (p : Answer A) (f : C → A)
    (inj : ∀ a b, f a=f b → a=b) :
    Mix.Small (fun u => ¬omits p (f u)) 2 := by
  have n : (entries p).length ≤ 2 := by cases p <;> simp [entries]
  have h : Mix.Small (fun a => ¬omits p a) 2 := by
    refine ⟨entries p,n,?_⟩
    intro a m
    apply Classical.byContradiction
    intro g
    exact m (fun b => ⟨fun e => g (by simp [e,entries]),fun e => g (by simp [e,entries])⟩)
  exact h.inverse f (fun _ e => e) (fun a b _ _ => inj a b)

theorem enough_clones (A : Type) (k : Nat) : enough (@Prod.fst A (Clones k)) (15*k+2) := by
  intro e l size
  let f : Clones k → A × Clones k := fun t => (e,t)
  let pool := (List.finRange (20+15*k)).map f
  have distinct : pool.Nodup :=
    Count.nd_map (fun _ _ h => (Prod.mk.inj h).2) (Count.fin_nd _)
  have avoid : Mix.Small (fun x => x∈l) (15*k+2+6) := ⟨l,size,fun _ h => h⟩
  obtain ⟨x,h,n⟩ := avoid.avoid distinct (by simp only [pool,List.length_map,List.length_finRange]; omega)
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl,n⟩

namespace Reader
variable (b : Reader C D k d)

def forbidden (js : List b.G.I) (fs : List b.F) (a : C) :=
  (a ∈ js.filterMap b.G.avoidLab) ∨
    ∃ j ∈ fs, ∃ t, b.table.role j t≠.blank ∧ b.G.lab t=a

theorem cost (js : List b.G.I) (fs : List b.F) (j : js.length ≤ k)
    (h : fs.length ≤ k) : Mix.Small (b.forbidden js fs) (15*k) := by
  have p : Mix.Small (fun a => a ∈ js.filterMap b.G.avoidLab) k :=
    ⟨_,Nat.le_trans (List.length_filterMap_le ..) j,fun _ e => e⟩
  have q := Mix.Small.overList fs (fun i _ => b.chart.selection i)
  exact (p.or q).mono (by omega)

theorem safe {b : Reader C D k d} {js : List b.G.I} {fs : List b.F} {u : b.T}
    (n : ¬ b.forbidden js fs (b.G.lab u)) (i : b.F) (hi : i∈fs) (x : b.V)
    (l : b.L u x) : x i=0 := by
  have h : b.table.role i u=.blank := Classical.byContradiction
    (fun bad => n (.inr ⟨i,hi,u,bad,rfl⟩))
  have eq : Mix.Filters.Role.left (Mix.Filters.radixPart δ) (b.table.role i u) (x i) := l i
  rw [h] at eq
  exact eq

theorem choose (g : Reader (Full E k i) D k d)
    (z : g.G.X) (js : List g.G.I) (fs : List g.F)
    (j : js.length ≤ k) (h : fs.length ≤ k)
    (e : E i) (p : Answer (Alphabet E k)) :
    ∃ a, a.1=e ∧ ¬popular (g.G.pattern z) a ∧ omits (g.G.read z) a ∧
      ¬g.forbidden js fs a ∧ omits p ⟨i,a⟩ := by
  have ext := common_cost p (Sigma.mk i) (fun _ _ e => eq_of_heq (Sigma.mk.inj e).2)
  obtain ⟨l,len,cov⟩ := (g.cost js fs j h).or ext
  obtain ⟨a,ae,np,om,good⟩ :=
    available g.G.hc (enough_clones (E i) k) g.G.A.pos e (g.G.pattern z) (g.G.read z) l len
  exact ⟨a,ae,np,om,fun bad => good (cov a (.inl bad)),
    Classical.byContradiction (fun bad => good (cov a (.inr bad)))⟩

end Reader
end GSH.Stages
