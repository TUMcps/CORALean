% run34: extreme numbers (a flat zonotope, intervals beyond 1e16 and near the largest number) and a factor of a
% constrained zonotope that its constraints fix.
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here);

R('reduce methF', ['Z = zonotope([2;3],[1;0]); I = interval(reduce(Z,''methF'',1)); out = sprintf(''[1;0] center [2;3]: inf %s sup %s, contains [1;3]: %d'', mat2str(infimum(I)''), mat2str(supremum(I)''), contains(I,[1;3]));']);
R('reduce methF flat', ['Z = zonotope([2;3],[1 2 0.5; 0 0 0]); I = interval(reduce(Z,''methF'',1)); out = sprintf(''inf %s sup %s, contains [-1.5;3]: %d'', mat2str(infimum(I)''), mat2str(supremum(I)''), contains(I,[-1.5;3]));']);
R('sin 1e16', 'S = sin(interval(1e16,1e16+2)); out = sprintf(''[%.17g, %.17g], sin(1e16+2) = %.17g'', infimum(S), supremum(S), sin(1e16+2));');
R('sin huge', 'x = 2.4577835828195725e306; S = sin(interval(x)); out = sprintf(''inf %.6g sup %.6g, sin = %.6g'', infimum(S), supremum(S), sin(x));');
R('cos 1e16', 'S = cos(interval(1e16)); out = sprintf(''inf %.17g sup %.17g, cos(1e16) = %.17g'', infimum(S), supremum(S), cos(1e16));');
R('cos huge', 'x = 2.4577835828195725e306; S = cos(interval(x)); out = sprintf(''inf %.6g sup %.6g, cos = %.6g'', infimum(S), supremum(S), cos(x));');
R('center', 'I = interval([1e308;-1e308],[1.5e308;1.5e308]); out = mat2str(center(I));');
C = 'cZ = conZonotope([0.125;0.3125], [0.03125 1.25 0; 8 -0.015625 20], [-0.25 0 0], -0.25); ';
R('zonoBundle fixed factor', [C 'zB = zonoBundle(cZ); out = ''no error'';']);
R('zonoBundle fixed factor set', [C 'I = interval(cZ); out = sprintf(''interval of cZ: %s'', mat2str([infimum(I) supremum(I)]));']);
