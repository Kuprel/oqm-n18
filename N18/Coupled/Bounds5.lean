import N18.Coupled.Chain

/-! # The edges and knot spacing for interval 5 -/

namespace N18.Coupled
open Quadrature Quadrature.Exact Quadrature.Exact.Certificate
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

def slab5 : Slab where
  c₀ := 237000
  c₁ := 250000
  S₀ := 971531
  S₁ := 968272
  fits := by
    refine ⟨243200/1000000,969976/1000000,?_⟩
    norm_num [side,Edge.Fits,Exact.read,D]

def line5_1 : Line := ⟨6000,138124,⟨0,33180⟩,145700,⟨0,35000⟩,2136⟩

theorem ends5_1 : line5_1.Ends ⟨0,1500⟩ ⟨6000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_1,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_1 : slab5.initial.Joins line5_1.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_1,Slab.initial,slab5,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_2 : Line := ⟨11000,146645,⟨0,26639⟩,153426,⟨0,27705⟩,6650⟩

theorem ends5_2 : line5_2.Ends ⟨0,2750⟩ ⟨11000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_2,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_2 : line5_1.strand.Joins line5_2.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_2,line5_1,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_3 : Line := ⟨24000,162553,⟨0,21513⟩,168660,⟨0,22915⟩,10236⟩

theorem ends5_3 : line5_3.Ends ⟨0,6000⟩ ⟨24000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_3,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_3 : line5_2.strand.Joins line5_3.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_3,line5_2,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_4 : Line := ⟨60000,182186,⟨0,12788⟩,189281,⟨0,13877⟩,22831⟩

theorem ends5_4 : line5_4.Ends ⟨0,15000⟩ ⟨60000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_4,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_4 : line5_3.strand.Joins line5_4.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_4,line5_3,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_5 : Line := ⟨96000,219395,⟨21392,0⟩,226511,⟨21659,0⟩,28507⟩

theorem ends5_5 : line5_5.Ends ⟨0,24000⟩ ⟨96000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_5,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_5 : line5_4.strand.Joins line5_5.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_5,line5_4,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_6 : Line := ⟨150000,272828,⟨33594,0⟩,276568,⟨34511,0⟩,31933⟩

theorem ends5_6 : line5_6.Ends ⟨0,37500⟩ ⟨150000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_6,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_6 : line5_5.strand.Joins line5_6.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_6,line5_5,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_7 : Line := ⟨200000,326733,⟨46153,0⟩,333143,⟨46699,0⟩,26973⟩

theorem ends5_7 : line5_7.Ends ⟨0,50000⟩ ⟨200000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_7,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_7 : line5_6.strand.Joins line5_7.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_7,line5_6,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_8 : Line := ⟨245000,388582,⟨50808,0⟩,391999,⟨53499,0⟩,26071⟩

theorem ends5_8 : line5_8.Ends ⟨0,61250⟩ ⟨188750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_8,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_8 : line5_7.strand.Joins line5_8.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_8,line5_7,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_9 : Line := ⟨290000,439699,⟨53883,0⟩,444065,⟨57076,0⟩,22251⟩

theorem ends5_9 : line5_9.Ends ⟨0,72500⟩ ⟨177500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_9,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_9 : line5_8.strand.Joins line5_9.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_9,line5_8,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_10 : Line := ⟨335000,487204,⟨51691,0⟩,491750,⟨55484,0⟩,24424⟩

theorem ends5_10 : line5_10.Ends ⟨0,83750⟩ ⟨166250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_10,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_10 : line5_9.strand.Joins line5_10.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_10,line5_9,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_11 : Line := ⟨375000,530346,⟨32638,0⟩,537666,⟨48092,0⟩,19481⟩

theorem ends5_11 : line5_11.Ends ⟨0,93750⟩ ⟨156250,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_11,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_11 : line5_10.strand.Joins line5_11.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_11,line5_10,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_12 : Line := ⟨420000,563634,⟨15056,0⟩,571901,⟨34358,0⟩,21789⟩

theorem ends5_12 : line5_12.Ends ⟨0,105000⟩ ⟨145000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_12,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_12 : line5_11.strand.Joins line5_12.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_12,line5_11,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_13 : Line := ⟨470000,600457,⟨0,5575⟩,608208,⟨11882,0⟩,24068⟩

theorem ends5_13 : line5_13.Ends ⟨0,117500⟩ ⟨132500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_13,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_13 : line5_12.strand.Joins line5_13.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_13,line5_12,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_14 : Line := ⟨530000,641840,⟨0,23199⟩,648901,⟨0,7906⟩,28560⟩

theorem ends5_14 : line5_14.Ends ⟨0,132500⟩ ⟨117500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_14,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_14 : line5_13.strand.Joins line5_14.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_14,line5_13,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_15 : Line := ⟨600000,691174,⟨0,42418⟩,697341,⟨0,29724⟩,33562⟩

theorem ends5_15 : line5_15.Ends ⟨0,150000⟩ ⟨100000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_15,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_15 : line5_14.strand.Joins line5_15.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_15,line5_14,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_16 : Line := ⟨690000,742115,⟨0,45071⟩,754801,⟨0,43062⟩,40471⟩

theorem ends5_16 : line5_16.Ends ⟨0,172500⟩ ⟨77500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_16,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_16 : line5_15.strand.Joins line5_16.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_16,line5_15,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_17 : Line := ⟨800000,795706,⟨0,34023⟩,808871,⟨0,33530⟩,39515⟩

theorem ends5_17 : line5_17.Ends ⟨0,200000⟩ ⟨50000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_17,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_17 : line5_16.strand.Joins line5_17.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_17,line5_16,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_18 : Line := ⟨885000,846691,⟨0,20285⟩,858945,⟨0,19759⟩,35168⟩

theorem ends5_18 : line5_18.Ends ⟨0,115000⟩ ⟨28750,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_18,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_18 : line5_17.strand.Joins line5_18.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_18,line5_17,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_19 : Line := ⟨940000,904199,⟨0,11930⟩,904887,⟨0,10015⟩,25259⟩

theorem ends5_19 : line5_19.Ends ⟨0,60000⟩ ⟨15000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_19,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_19 : line5_18.strand.Joins line5_19.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_19,line5_18,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_20 : Line := ⟨974000,948833,⟨0,1101⟩,951534,⟨0,949⟩,18323⟩

theorem ends5_20 : line5_20.Ends ⟨0,26000⟩ ⟨6500,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_20,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_20 : line5_19.strand.Joins line5_20.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_20,line5_19,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

def line5_21 : Line := ⟨992000,976349,⟨0,0⟩,973344,⟨0,0⟩,5292⟩

theorem ends5_21 : line5_21.Ends ⟨0,8000⟩ ⟨2000,0⟩ := by
  norm_num [Line.Ends,Line.Bounded,line5_21,Count.unit,Exact.read,D,lo,hi,max_def,min_def,abs_of_nonpos]

theorem joins5_21 : line5_20.strand.Joins line5_21.strand := by
  norm_num [Strand.Joins,Strand.left,Strand.right,Knot.Reaches,Line.strand,line5_21,line5_20,
    Count.unit,Exact.read,D,lo,hi,max_def,min_def]

end
end N18.Coupled
