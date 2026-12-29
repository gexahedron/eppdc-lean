"""Words of build/parts/10_finite_d.tex, typed once here; check_text.py compares them with the tables of the part file."""
# five exchanges: row -> (added edges, L3, L4, R0, R1, R2, L5); a word 'w+' means: w, optionally extended (one of the two)
BASE = '01 04 12 13 14 23 34 35 45'
FIVE = {'none': ('', ('31', '401', '2'), ('0413', '1453', '2'), ('23', '53', '4')),
        '03,15': ('03 15', ('301', '4031', '2'), ('04153', '1453', '2'), ('23', '513', '4'))}
LOW = [('10', '21'), ('1', '210')]
UP = [('345', '4'), ('34', '45')]
# relaxed paw, order w,t,p,q = 0,1,2,3, edges 01 12 13 23 (leaf 0 at 1)
PAW = '01 12 13 23'
# octahedron, missing 05 13 24
OCT = '01 02 03 04 12 14 15 23 25 34 35 45'
OCT1 = [('301', '4012'), ('3012', '401')]            # L2 = 20
OCT2 = [('30', '4012'), ('3012', '40')]              # L2 = 201
OCTR = [('025143', '514032'), ('034152', '514023')]  # R0, L5
OCT3 = ['1253 2354 345', '12354 253 345', '12345 253 354', '1253 2345 354']
