-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.Adinkra.AdinkraSmithRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  apply AdinkraSmithRefutation.result
  intro W _ _ q G neighbor sign height order hAdinkra hInteger
  have hGraph : AdinkraSmithThree.IsAdinkra G neighbor sign height :=
    { colorsPos := hAdinkra.colorsPos
      nonempty := hAdinkra.nonempty
      bipartite := hAdinkra.bipartite
      matching := hAdinkra.matching
      loopless := hAdinkra.loopless
      adj_iff := hAdinkra.adj_iff
      uniqueColor := hAdinkra.uniqueColor
      symmetricSign := hAdinkra.symmetricSign
      signUnit := hAdinkra.signUnit
      squareDistinct := by
        simpa only [AdinkraSmithThree.alternatingSquare, AdinkraPrismGraph.alternatingSquare]
          using hAdinkra.squareDistinct
      squareCloses := hAdinkra.squareCloses
      oddDash := hAdinkra.oddDash
      heightStep := hAdinkra.heightStep }
  have hInteger' :
      AdinkraSmithThree.HasSmithFactors
        (Matrix.reindex order order (AdinkraSmithThree.signedLaplacian neighbor sign))
        (AdinkraSmithThree.integerFactors (Fintype.card W) (q + 1)) := by
    simpa only [AdinkraSmithThree.HasSmithFactors, AdinkraSmithRefutation.HasSmithFactors,
      AdinkraSmithThree.signedLaplacian, AdinkraSmithRefutation.signedLaplacian,
      AdinkraSmithThree.colorMatrix, AdinkraSmithRefutation.colorMatrix,
      AdinkraSmithThree.integerFactors, AdinkraSmithRefutation.integerFactors,
      AdinkraSmithThree.halfFactors, AdinkraSmithRefutation.halfFactors] using hInteger
  simpa only [AdinkraSmithThree.HasSmithFactors, AdinkraSmithRefutation.HasSmithFactors,
    AdinkraSmithThree.polynomialLaplacian, AdinkraSmithRefutation.polynomialLaplacian,
    AdinkraSmithThree.colorMatrix, AdinkraSmithRefutation.colorMatrix,
    AdinkraSmithThree.polynomialFactors, AdinkraSmithRefutation.polynomialFactors,
    AdinkraSmithThree.halfFactors, AdinkraSmithRefutation.halfFactors]
    using conjecture W q G neighbor sign height order hGraph hInteger'
