"""Only the upper bound on the affine character enters the strictness proof."""
from pathlib import Path
def squeeze_files(lib):
    result={}
    for key,param,rest in [('JetStrictEndpoint','1 le_rfl',''),
                           ('TwoSeriesStrictEndpoint','n hn',', ← finrank_grading_twoSeries')]:
        f=Path('VOA/Examples')/(key+'.lean')
        s=lib[f].decode()
        before='  have h1 := h N\n  rw [← AffineSl2BoundaryCharacter.character_eq_product '+param+',\n'
        old=before+'    AffineSl2BoundaryCharacter.coeff_character'+rest+'] at h1\n  exact_mod_cast h1'
        if s.count(old)!=1:raise ValueError(f)
        new='  have h1 := (AffineSl2BoundaryCharacter.coeff_character_le_product '+param+' N).trans (h N)\n'
        new+='  rw [AffineSl2BoundaryCharacter.coeff_character'+rest+'] at h1\n  exact_mod_cast h1'
        s=s.replace('via the proved Arakawa–Dai character theorem\n  `character_eq_product 1`',
                    'via the affine character upper bound\n  `coeff_character_le_product 1`')
        s=s.replace('`character_eq_product n` is at most','`product n` is at most')
        result[f]=s.replace(old,new).replace('import VOA.Examples.AffineSl2BoundaryMainTheorems',
            '-- Atlas 28 uses only the upper bound on the affine character.\n'
            'import VOA.Examples.AffineSl2BoundaryVacuumCharacter').encode()
    return result
