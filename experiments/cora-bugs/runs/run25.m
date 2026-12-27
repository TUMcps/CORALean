% run25: the support function of a constrained polynomial zonotope by quadProg, all vertices of a flat interval,
% and the union of a constrained zonotope with a set of another class.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);
c = 'S = conPolyZono([1;0],[1 0;0.5 1],[1 1;0 2],[1 -0.5],0.7,[1 0;0 1],[0.25;0]); ';
R('conPolyZono supportFunc_ quadProg', [c 'I = interval(S,''quadProg''); out = sprintf(''x1 in [%.4f, %.4f]'', infimum(I(1)), supremum(I(1)));']);
R('conPolyZono supportFunc_ interval', [c 'I = interval(S,''interval''); out = sprintf(''x1 in [%.4f, %.4f]'', infimum(I(1)), supremum(I(1)));']);
% members of S: a2 in [-1,1], a1 = 0.7 + 0.5 a2, a3 = +-1 (the constraint; x1 = 1 + a1 + 0.25 a3)
R('conPolyZono members', [c 'a2 = linspace(-1,0.6,1601); a1 = 0.7+0.5*a2; x1 = 1 + a1; out = sprintf(''x1 of members up to %.4f, factors within [-1,1]: %d'', max(x1)+0.25, all(abs(a1)<=1 & abs(a2)<=1));']);
R('interval randPoint_ all', 'p = randPoint(interval([0;0],[1;0]),''all'',''extreme''); out = mat2str(p);');
R('interval randPoint_ all full', 'p = randPoint(interval([0;0],[1;1]),''all'',''extreme''); out = mat2str(p);');
R('conZonotope or', 'or(conZonotope([0;0],eye(2)), ellipsoid(eye(2))); out = ''no error'';');
